import RamLinearTime.Automata.Membership

/-! Which part of the partial table must be colored?
Use only the closure of the start under prescribed transitions. -/
namespace RamLinearTime.IncompleteDFA.Audit
variable {I : IncompleteDFA} {k : ℕ}

inductive Forced (I : IncompleteDFA) : ℕ → Prop where
  | start : Forced I I.start
  | go {q a t : ℕ} : Forced I q → (q,a,t) ∈ I.transitions → Forced I t

structure Valid (I : IncompleteDFA) : Prop where
  start : I.start < I.states
  inside : ∀ e ∈ I.transitions, e.1 < I.states ∧ e.2.1 < I.letters ∧ e.2.2 < I.states
  det : Determines I.transitions (fun e => (e.1,e.2.1)) (·.2.2)

structure Fits (I : IncompleteDFA) (R : ℕ → Prop) (c : ℕ → Fin k) : Prop where
  accept : ∀ q r, R q → R r → c q = c r → (q ∈ I.accepting ↔ r ∈ I.accepting)
  step : ∀ e ∈ I.transitions, ∀ f ∈ I.transitions, R e.1 → R f.1 →
    c e.1 = c f.1 → e.2.1 = f.2.1 → c e.2.2 = c f.2.2

theorem forced_fit (v : Valid I) (m : Merging I k) : Fits I (Forced I) m.merge := by
  have reach (q) (h : Forced I q) : m.Reachable q := by
    induction h with
    | start => exact m.start
    | @go q a t _ mem ih =>
      have eq : m.step q a = t := m.completes _ mem
      exact eq ▸ m.reachable ih (v.inside _ mem).2.1
  refine ⟨fun q r x y => m.accepting (reach q x) (reach r y), ?_⟩
  intro e he f hf x y eq a
  rw [← m.completes e he, ← m.completes f hf, ← a]
  exact m.commutes (reach _ x) (reach _ y) eq (v.inside _ he).2.1

theorem exact_labels (v : Valid I) (c : ℕ → Fin k) (fit : Fits I (Forced I) c) :
    ∃ label, I.Labelled k label ∧ ∀ q, label q < k ↔ Forced I q := by
  classical
  let l := fun q => if Forced I q then (c q).val else k
  have small (q) : l q < k ↔ Forced I q := by unfold l; split <;> simp [*]
  have same (q r) (x : Forced I q) (y : Forced I r) :
      l q = l r ↔ c q = c r := by simp [l,x,y,Fin.val_inj]
  have next (e) (h : e ∈ I.transitions) (f : Forced I e.1) : Forced I e.2.2 :=
    Forced.go f h
  refine ⟨l, ⟨⟨v.start, (small _).mpr .start⟩, fun e h =>
    ⟨(v.inside _ h).1, (v.inside _ h).2.1, (v.inside _ h).2.2,
      fun p => (small _).mpr (next e h ((small _).mp p))⟩, v.det, ?_, ?_⟩, small⟩
  · intro e he f hf eq
    obtain ⟨colors, a⟩ := Prod.mk.inj eq
    dsimp only
    refine ite_congr (by rw [colors]) (fun z => ?_) fun _ => rfl
    have x := (small e.1).mp (colors ▸ z)
    have y := (small f.1).mp z
    exact (same _ _ (next e he x) (next f hf y)).mpr
      (fit.step e he f hf x y ((same _ _ x y).mp colors) a)
  · intro q _ r _ eq
    have colors := (Prod.mk.inj eq).1
    dsimp only
    by_cases x : Forced I q
    · have y : Forced I r := (small _).mp (colors ▸ (small _).mpr x)
      simp only [(small _).mpr x, (small _).mpr y, true_and,
        fit.accept q r x y ((same _ _ x y).mp colors)]
    · have y : ¬Forced I r := fun h => x ((small _).mp (colors.symm ▸ (small _).mpr h))
      simp [small, x, y]

theorem characterization : I.ReducesTo k ↔ Valid I ∧ ∃ c : ℕ → Fin k, Fits I (Forced I) c := by
  constructor
  · intro h
    obtain ⟨l, _, works⟩ := h.exists_labelled
    obtain ⟨⟨start, _⟩, inside, det, _⟩ := works l (fun _ _ => rfl)
    have v : Valid I := ⟨start, fun e he =>
      ⟨(inside e he).1, (inside e he).2.1, (inside e he).2.2.1⟩, det⟩
    obtain ⟨m⟩ := h.nonempty_merging
    exact ⟨v,m.merge,forced_fit v m⟩
  · rintro ⟨v,c,f⟩
    obtain ⟨_, label, _⟩ := exact_labels v c f
    exact label.reducesTo

theorem with_merging : I.ReducesTo k ↔ Valid I ∧ Nonempty (Merging I k) := by
  refine ⟨fun h => ⟨(characterization.mp h).1,h.nonempty_merging⟩, ?_⟩
  rintro ⟨v,⟨m⟩⟩
  exact characterization.mpr ⟨v,m.merge,forced_fit v m⟩

/-- A prescribed transition from the start leaves the state set.
The merging helper on its own can still assign a color to that target. -/
def outside : IncompleteDFA := ⟨1,1,0,[],[(0,0,1)]⟩

theorem outside_gap : Nonempty (Merging outside 1) ∧ ¬ outside.ReducesTo 1 := by
  constructor
  · refine ⟨⟨fun _ _ => 1, fun _ => 0, fun _ => True, ?_, trivial,
      fun _ _ => trivial, ?_, ?_⟩⟩
    · simp [outside]
    · simp [outside]
    · intros; rfl
  · intro h
    have e := (characterization.mp h).1.inside (0,0,1) (by simp [outside])
    simp [outside] at e

/-- All states are named. The letter 0 counts down. Only the destination
at the start on letter 1 changes. -/
def chain (n jump : ℕ) : IncompleteDFA :=
  ⟨n,2,0,[0],(List.range n).flatMap fun q =>
    [(q,0,q-1), (q,1,if q = 0 then jump else 0)]⟩

variable {n j : ℕ}

theorem row (q a t : ℕ) : (q,a,t) ∈ (chain n j).transitions ↔
    q < n ∧ ((a = 0 ∧ t = q-1) ∨ (a = 1 ∧ t = if q = 0 then j else 0)) := by
  simp only [chain, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  grind

theorem valid_chain (hj : j < n) : Valid (chain n j) := by
  refine ⟨show 0 < n by omega, ?_, ?_⟩
  · rintro ⟨q,a,t⟩ h
    rw [row] at h
    change q < n ∧ a < 2 ∧ t < n
    grind
  · rintro ⟨q,a,t⟩ h ⟨r,b,u⟩ g eq
    rw [row] at h g
    change (q,a) = (r,b) at eq
    change t = u
    grind

theorem one (hn : 0 < n) : (chain n 0).ReducesTo 1 := by
  have only (q : ℕ) (h : Forced (chain n 0) q) : q = 0 := by
    induction h with
    | start => rfl
    | go _ mem ih => rw [row] at mem; grind
  refine characterization.mpr ⟨valid_chain hn, fun _ => 0, ?_, ?_⟩
  · intro q r x y _
    rw [only q x, only r y]
  · intros; rfl

theorem all_cost (R : ℕ → Prop) (all : ∀ q < n, R q)
    (c : ℕ → Fin k) (h : Fits (chain n j) R c) : n ≤ k := by
  have inj (q r : ℕ) (x : q < n) (y : r < n) (eq : c q = c r) : q = r := by
    induction q generalizing r with
    | zero =>
      have := h.accept _ _ (all _ x) (all _ y) eq
      simpa [chain, eq_comm] using this
    | succ q ih =>
      cases r with
      | zero =>
        have := h.accept _ _ (all _ x) (all _ y) eq
        simp [chain] at this
      | succ r =>
        exact congrArg Nat.succ (ih r (by omega) (by omega) (h.step (q+1,0,q)
          ((row ..).mpr ⟨x,.inl ⟨rfl,rfl⟩⟩) (r+1,0,r) ((row ..).mpr ⟨y,.inl ⟨rfl,rfl⟩⟩)
          (all _ x) (all _ y) eq rfl))
  have small : Function.Injective (fun q : Fin n => c q.val) := fun q r eq =>
    Fin.ext (inj q r q.2 r.2 eq)
  simpa using Fintype.card_le_of_injective _ small

theorem edited_lower (hn : 0 < n) (red : (chain n (n-1)).ReducesTo k) : n ≤ k := by
  have any (q : ℕ) (l : q < n) : Forced (chain n (n-1)) q := by
    have qb : q ≤ n-1 := by omega
    clear l
    induction qb using Nat.decreasingInduction with
    | self => exact .go .start ((row 0 1 _).mpr ⟨hn,.inr ⟨rfl,rfl⟩⟩)
    | of_succ q lt ih => exact .go ih ((row (q+1) 0 q).mpr ⟨by omega,.inl ⟨rfl,rfl⟩⟩)
  obtain ⟨_,c,fit⟩ := characterization.mp red
  exact all_cost _ any c fit

theorem edited_upper (hn : 0 < n) : (chain n (n-1)).ReducesTo n := by
  have v : Valid (chain n (n-1)) := valid_chain (by omega)
  let c := fun q : ℕ => (⟨q % n, Nat.mod_lt q hn⟩ : Fin n)
  have equal (q r : ℕ) (x : q < n) (y : r < n) (e : c q = c r) : q = r := by
    simpa [c,Fin.ext_iff,Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y] using e
  have inside (q : ℕ) (h : Forced (chain n (n-1)) q) : q < n := by
    cases h with
    | start => exact hn
    | go _ mem => exact (v.inside _ mem).2.2
  refine characterization.mpr ⟨v,c,?_,?_⟩
  · intro q r x y e
    rw [equal q r (inside q x) (inside r y) e]
  · intro e he f hf x y eq a
    have same := equal _ _ (inside _ x) (inside _ y) eq
    exact congrArg c (v.det e he f hf (Prod.ext same a))

#print axioms forced_fit
#print axioms exact_labels
#print axioms characterization
#print axioms with_merging
#print axioms outside_gap
#print axioms row
#print axioms valid_chain
#print axioms one
#print axioms all_cost
#print axioms edited_lower
#print axioms edited_upper
end RamLinearTime.IncompleteDFA.Audit
