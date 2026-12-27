import Shared.Complexity.Machines.Time

/- A lower bound for the construction in Machines/Time.lean.
   Neither the core's running time nor the size of its answer is assumed. -/
namespace PaddingAudit
open Complexity

variable {α : Type} [Coded α] {T : α → ℕ} {a : α} {init test step core : Term}

/-- The initialization, test and update contracts used in the equality search. -/
structure Search (T : α → ℕ) (init test step : Term) (a : α) : Prop where
  start : ∃ s, Eval init (enc a) (enc (a, (0 : ℕ))) s
  check : ∀ i : ℕ, ∃ b s, Eval test (enc (a,i)) b s ∧ (b = .nil ↔ i = T a)
  next : ∀ i : ℕ, ∃ s, Eval step (enc (a,i)) (enc (a,i+1)) s

theorem reaches (h : Search T init test step a) :
    ∃ s, Eval (.comp (.loop test step) init) (enc a) (paddedBy T a) s := by
  have rest (r i : ℕ) (eq : i + r = T a) :
      ∃ s, Eval (.loop test step) (enc (a,i)) (paddedBy T a) s := by
    induction r generalizing i with
    | zero =>
      have eq' : i = T a := by omega
      obtain ⟨b,s,e,k⟩ := h.check i
      rw [k.mpr eq'] at e
      subst i
      exact ⟨_, .done e⟩
    | succ r ih =>
      obtain ⟨b,s,e,k⟩ := h.check i
      obtain ⟨_,u⟩ := h.next i
      obtain ⟨_,tail⟩ := ih (i+1) (by omega)
      exact ⟨_, .again e (fun empty => by have := k.mp empty; omega) u tail⟩
  obtain ⟨_,s⟩ := h.start
  obtain ⟨_,r⟩ := rest (T a) 0 (Nat.zero_add _)
  exact ⟨_, .comp s r⟩

theorem charge (h : Search T init test step a) {out : Tree} {steps : ℕ}
    (run : Eval (.comp core (.comp (.loop test step) init)) (enc a) out steps) :
    2 * T a + 3 ≤ steps := by
  obtain ⟨_,expected⟩ := reaches h
  cases run with
  | comp lead _ =>
    have budget := lead.size_le
    rw [lead.unique expected] at budget
    change (enc a).size + (enc (T a)).size + 1 ≤ _ at budget
    rw [size_enc_nat] at budget
    omega

/-- Existence of these exact subroutines from the same premise as the
    forward construction of a machine from the padded term. -/
theorem available (T : α → ℕ)
    (hT : PDec (enc : α × ℕ → Tree) fun p => T p.1 ≤ p.2) :
    ∃ init test step : Term, ∀ a, Search T init test step a := by
  classical
  have next : PTime (enc : α × ℕ → Tree) fun p => (p.1, p.2 + 1) :=
    PTime.self.fst.pair PTime.self.snd.succ
  obtain ⟨step, _, _, advance⟩ := next
  obtain ⟨test, _, _, check⟩ := PTime.decide (pdec_eq_of_pdec_le hT).not
  obtain ⟨init, _, _, start⟩ := (PTime.self (α := α)).pair (.const (0 : ℕ))
  refine ⟨init, test, step, fun a => ⟨⟨_, start a⟩, fun i => ?_, fun i => ⟨_, advance (a,i)⟩⟩⟩
  exact ⟨_, _, check (a,i), by rw [enc_bool_eq_nil]; simp only [decide_eq_false_iff_not, not_not]; exact eq_comm⟩

theorem general {n : α → ℕ} (hn : PTime enc n) :
    ∃ init test step : Term, ∀ (a : α) (core : Term) (out : Tree) (s : ℕ),
      Eval (.comp core (.comp (.loop test step) init)) (enc a) out s →
      2 * (n a ^ Nat.log 2 (n a)) + 3 ≤ s := by
  obtain ⟨i,t,u,h⟩ := available (fun a => n a ^ Nat.log 2 (n a)) (pdec_pow_le hn (.log (.const 2) hn))
  exact ⟨i,t,u,fun a _ _ _ run => charge (h a) run⟩

open Complexity.Stacks

/-- Command used by Term.exists_machine_word, including input and output. -/
noncomputable def cmd (pre core : Term) : Cmd :=
  move B A ;; move A M ;; (Term.comp core pre).code ;; take true false ;; move A B

/-- A real visit to the state between the two computations, independent
    of which core is selected. The main stack contains the entire word. -/
theorem visit {pre : Term} {x z : Tree} {m : ℕ} (ev : Eval pre x z m) (core : Term) :
    ∃ k, ((cmd pre core).stackMachine.run x.word k).state ≠ none ∧ z.size ≤ k := by
  let c := cmd pre core
  have r₁ := run_moveBA x.word [] [] []
  have r₂ := run_moveAM x.word.reverse [] [] []
  have r₃ := ev.on le_rfl []
  simp only [List.append_nil, List.reverse_reverse] at r₁ r₂ r₃
  have inside : Contains c.stackMachine
      (move B A ;; move A M ;; (pre.code ;; core.code) ;; take true false ;; move A B)
      .inl (.inr (some true)) := c.contains
  have front := r₁.reaches (w := x.word) _ _ (fun l => inside (.inl l))
  have mid := r₂.reaches (w := x.word) _ _ (fun l => inside (.inr (.inl l)))
  have last := r₃.reaches (w := x.word) _ _ (fun l => inside (.inr (.inr (.inl (.inl l)))))
  obtain ⟨k, _, (e : c.stackMachine.run x.word k = _)⟩ :=
    (((c.reaches_read x.word).trans front).trans mid).trans last
  refine ⟨k, ?_, ?_⟩
  · change (c.stackMachine.run x.word k).state ≠ none
    rw [e]
    exact Option.some_ne_none _
  · have sz := c.stackMachine.length_stack_le x.word ⟨some c.stackMachine.start, 1, fun _ => [], []⟩ k M
    rw [← StackMachine.run, e] at sz
    simpa [St.at, St.get, Tree.length_word, M] using sz

/-- For *any* simulator satisfying the actual two-step simulation contract,
    a halt through 2k steps is impossible if the stack machine is live at k. -/
theorem compiled (h : Search T init test step a) (core : Term) (U : TuringMachine)
    (sim : ∀ x y t, U.Outputs x y (2 * t) ↔
      let s := (cmd (.comp (.loop test step) init) core).stackMachine.run x t
      s.state = none ∧ s.output = y)
    (out : List Bool) (t : ℕ) (halt : U.Outputs (enc a).word out t) :
    2 * ((enc a).size + 2 * T a + 2) < t := by
  obtain ⟨_,e⟩ := reaches h
  obtain ⟨k,live,sz⟩ := visit e core
  change (enc a).size + (enc (T a)).size + 1 ≤ k at sz
  rw [size_enc_nat] at sz
  by_contra! early
  exact live (((sim _ out k).mp (halt.mono (by omega))).1)

/-- The simulation premise is realized. The lower bound holds for the same
    machine that actually returns the desired answer, on each input. -/
theorem paid_run {n : α → ℕ} (hn : PTime enc n) {β : α → Type} [∀ a, Coded (β a)]
    {f : ∀ a, β a} (hf : PTime (paddedBy fun a => n a ^ Nat.log 2 (n a)) f) :
    ∃ U : TuringMachine, ∀ a,
      (∃ t, U.Outputs (encode a) (encode (f a)) t) ∧
      ∀ out t, U.Outputs (encode a) out t →
        2 * ((enc a).size + 2 * n a ^ Nat.log 2 (n a) + 2) < t := by
  obtain ⟨i,t,u,h⟩ := available (fun a => n a ^ Nat.log 2 (n a)) (pdec_pow_le hn (.log (.const 2) hn))
  obtain ⟨algorithm,_,_,solve⟩ := hf
  let c := cmd (.comp (.loop t u) i) algorithm
  have := c.fintypeLab
  obtain ⟨U,sim,_⟩ := c.stackMachine.exists_machine
  refine ⟨U, fun a => ⟨?_,compiled (h a) algorithm U sim⟩⟩
  obtain ⟨_,start⟩ := reaches (h a)
  have ev := start.comp (solve a)
  have load := run_moveBA (enc a).word [] [] []
  have read := run_moveAM (enc a).word.reverse [] [] []
  have work := ev.on le_rfl []
  have save := run_take true false (enc (f a)) [] [] []
  have write := run_moveAB (enc (f a)).word.reverse [] [] []
  simp only [sel, Bool.cond_true, Bool.cond_false, List.append_nil, List.reverse_reverse] at load read work save write
  have run := load.seq (read.seq (work.seq (save.seq write)))
  obtain ⟨k, _, (e : c.stackMachine.run (encode a) k = _)⟩ :=
    ((c.reaches_read (encode a)).trans (run.reaches _ _ c.contains)).trans (c.reaches_print (encode a) (encode (f a)) [])
  exact ⟨_, (sim _ _ k).mpr (by rw [e]; exact ⟨rfl, rfl⟩)⟩

#print axioms reaches
#print axioms charge
#print axioms available
#print axioms general
#print axioms visit
#print axioms compiled
#print axioms paid_run
end PaddingAudit
