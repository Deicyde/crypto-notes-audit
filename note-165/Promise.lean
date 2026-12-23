import RamLinearTime.Automata

namespace RamLinearTime

/-- A well-formed list of transitions may repeat the same triple.
At any given (state, letter), two different targets are forbidden. -/
structure Proper (I : IncompleteDFA) (k : Nat) : Prop where
  targetStates : 0 < k ∧ k ≤ I.states
  alphabet : 0 < I.letters
  initial : I.start < I.states
  finalStates : ∀ q ∈ I.accepting, q < I.states
  finalUnique : I.accepting.Nodup
  inRange : ∀ e ∈ I.transitions,
    e.1 < I.states ∧ e.2.1 < I.letters ∧ e.2.2 < I.states
  deterministic : ∀ q a u v, (q, a, u) ∈ I.transitions →
    (q, a, v) ∈ I.transitions → u = v

/-- Each entry in the reduction respects its declared dimensions. -/
theorem entries_valid (E : Equations) (e : Nat × Nat × Nat)
    (h : e ∈ E.automaton.transitions) :
    e.1 < E.automaton.states ∧ e.2.1 < E.automaton.letters ∧ e.2.2 < E.automaton.states := by
  obtain ⟨i, hi, hi'⟩ := List.mem_flatMap.mp h
  have lt := List.mem_range.mp hi
  have hm := Nat.mod_lt i E.constants_pos
  have le := E.constants_le
  have hn := E.names_lt i
  simp only [Equations.transitionsAt, List.mem_cons, List.not_mem_nil, or_false] at hi'
  rcases hi' with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- This check includes the NO instances. Solvability is never assumed. -/
theorem deterministic (E : Equations) (q a u v : Nat)
    (hu : (q,a,u) ∈ E.automaton.transitions)
    (hv : (q,a,v) ∈ E.automaton.transitions) : u = v := by
  obtain ⟨i, mi, hi⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, mj, hj⟩ := List.mem_flatMap.mp hv
  have li := List.mem_range.mp mi
  have lj := List.mem_range.mp mj
  have ai := Nat.mod_lt i E.constants_pos
  have aj := Nat.mod_lt j E.constants_pos
  have le := E.constants_le
  simp only [Equations.transitionsAt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi hj
  rcases hi with h | h | h | h | h <;> rcases hj with g | g | g | g | g <;>
    first | omega | (have ij : i = j := (by omega); subst j; omega)

theorem proper_image (E : Equations) : Proper E.automaton (E.constants + 1) where
  targetStates := by have := E.constants_le; simp only; omega
  alphabet := by simp only; omega
  initial := by have := E.constants_le; simp only; omega
  finalStates := by simp
  finalUnique := by simp
  inRange := entries_valid E
  deterministic := deterministic E

#print axioms proper_image
end RamLinearTime

namespace RamLinearTime.Equations

abbrev Triple := Nat × Nat × Nat

def fixedRow (c : Nat) : List Triple := [(c + 1,0,c + 1), (c + 1,1,c)]

def specific (E : Equations) (i : Nat) : List Triple :=
  [(E.constants, i + E.size + 2, i + E.size + 1),
   (i + E.size + 1, 0, E.argument i + 1),
   (i + E.size + 1, E.function i + 2, E.value i + 1)]

def uniqueDFA (E : Equations) : IncompleteDFA := { E.automaton with
  transitions := (List.range E.constants).flatMap fixedRow ++ (List.range E.size).flatMap E.specific }

theorem same_entries (E : Equations) (e : Triple) :
    e ∈ E.uniqueDFA.transitions ↔ e ∈ E.automaton.transitions := by
  change e ∈ (List.range E.constants).flatMap fixedRow ++ (List.range E.size).flatMap E.specific ↔
    e ∈ (List.range E.size).flatMap E.transitionsAt
  have split (i : Nat) : E.transitionsAt i = fixedRow (i % E.constants) ++ E.specific i := rfl
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, split]
  constructor
  · rintro (⟨c, hc, mem⟩ | ⟨i, hi, mem⟩)
    · refine ⟨c, Nat.lt_of_lt_of_le hc E.constants_le, Or.inl ?_⟩
      rwa [Nat.mod_eq_of_lt hc]
    · exact ⟨i, hi, Or.inr mem⟩
  · rintro ⟨i, hi, mem | mem⟩
    · exact Or.inl ⟨_, Nat.mod_lt i E.constants_pos, mem⟩
    · exact Or.inr ⟨i, hi, mem⟩

def newKey (e f : Triple) : Prop := e.1 ≠ f.1 ∨ e.2.1 ≠ f.2.1

theorem unique_keys (E : Equations) : E.uniqueDFA.transitions.Pairwise newKey := by
  have le := E.constants_le
  change ((List.range E.constants).flatMap fixedRow ++ (List.range E.size).flatMap E.specific).Pairwise newKey
  rw [List.pairwise_append, List.pairwise_flatMap, List.pairwise_flatMap]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp [fixedRow, newKey]
  · refine List.pairwise_lt_range.imp ?_
    intro a b lt e he f hf
    simp [fixedRow] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp only [newKey] <;> omega
  · intro i hi
    simp [specific, newKey] <;> omega
  · refine List.pairwise_lt_range.imp ?_
    intro i j lt e he f hf
    simp [specific] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;> simp only [newKey] <;> omega
  · intro e he f hf
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
    obtain ⟨i, hi, hf⟩ := List.mem_flatMap.mp hf
    have := List.mem_range.mp hc
    simp [fixedRow] at he
    simp [specific] at hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl | rfl <;> simp only [newKey] <;> omega

theorem flat_size (f : Nat → List Triple) (k : Nat) (h : ∀ i, (f i).length = k) (n : Nat) :
    ((List.range n).flatMap f).length = k * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.mul_succ]; simp [h]

theorem counts (E : Equations) :
    E.automaton.transitions.length = 5 * E.size ∧
    E.uniqueDFA.transitions.length = 2 * E.constants + 3 * E.size := by
  refine ⟨flat_size E.transitionsAt 5 (fun _ => rfl) _, ?_⟩
  change ((List.range E.constants).flatMap fixedRow ++ (List.range E.size).flatMap E.specific).length = _
  rw [List.length_append, flat_size fixedRow 2 (fun _ => rfl), flat_size E.specific 3 (fun _ => rfl)]

/-- The reduction repeats the template containing a memory equation and
eight table equations, hence at least nine equations before padding. -/
theorem redundant_fraction (E : Equations) (l : Nat) (minimum : 9 ≤ l)
    (shape : E.size = E.constants * (2 * l + 2)) :
    38 * E.automaton.transitions.length ≤
      100 * (E.automaton.transitions.length - E.uniqueDFA.transitions.length) := by
  have room : E.constants * 20 ≤ E.size :=
    shape ▸ Nat.mul_le_mul_left _ (show 20 ≤ 2 * l + 2 by omega)
  rw [(counts E).1, (counts E).2]
  omega

theorem same_requirements (E : Equations) (P : Triple → Prop) :
    (∀ e ∈ E.uniqueDFA.transitions, P e) ↔ (∀ e ∈ E.automaton.transitions, P e) := by
  simp only [same_entries]

#print axioms same_entries
#print axioms unique_keys
#print axioms redundant_fraction
#print axioms same_requirements
end RamLinearTime.Equations

namespace RamLinearTime
open Complexity.WordRAM

namespace Equations
variable (E : Equations)

/-- Dropping the redundant rows preserves completion for every target size. -/
theorem unique_reduces (k : ℕ) : E.uniqueDFA.ReducesTo k ↔ E.automaton.ReducesTo k := by
  constructor
  · rintro ⟨A,B,l,h,a,t⟩
    exact ⟨A,B,l,h,a,fun e he => t e ((E.same_entries e).mpr he)⟩
  · rintro ⟨A,B,l,h,a,t⟩
    exact ⟨A,B,l,h,a,fun e he => t e ((E.same_entries e).mp he)⟩

theorem unique_proper : Proper E.uniqueDFA (E.constants+1) := by
  have h := proper_image E
  exact ⟨h.targetStates, h.alphabet, h.initial, h.finalStates, h.finalUnique,
    fun e he => h.inRange e ((E.same_entries e).mp he),
    fun q a u v hu hv => h.deterministic q a u v ((E.same_entries _).mp hu) ((E.same_entries _).mp hv)⟩

/-- The serialization uses exactly three words for each listed transition. -/
theorem encoded_count (I : IncompleteDFA) :
    I.code.length = 4 + I.accepting.length + 3 * I.transitions.length := by
  have size (l : List Triple) :
      (l.flatMap (fun e => [e.1,e.2.1,e.2.2])).length = 3 * l.length := by
    induction l with
    | nil => rfl
    | cons e l h =>
      rw [List.flatMap_cons, List.length_append, h]
      change 3 + 3 * l.length = 3 * (l.length + 1)
      omega
  unfold IncompleteDFA.code
  rw [List.length_append, List.length_append, size]
  rfl

theorem length_unique : E.uniqueDFA.code.length = 9*E.size + 6*E.constants + 5 := by
  rw [encoded_count, (counts E).2]
  change 4 + 1 + _ = _
  omega

theorem short_code : E.uniqueDFA.code.length ≤ E.automaton.code.length := by
  rw [length_unique, length_code]
  have := E.constants_le
  omega

def strictInput : Input where
  entries := (E.constants+1) :: E.uniqueDFA.code
  two_le := by rw [List.length_cons, length_unique]; omega
  small := by
    have le := E.constants_le
    have ht := E.unique_proper.inRange
    rw [List.length_cons, length_unique]
    unfold IncompleteDFA.code
    change ∀ a ∈ (E.constants+1) :: ([2*E.size+1,2*E.size+2,E.constants,1] ++ [0] ++
       E.uniqueDFA.transitions.flatMap fun e => [e.1,e.2.1,e.2.2]), a < _
    simp only [List.cons_append,List.nil_append,List.forall_mem_cons,List.forall_mem_flatMap,
      List.not_mem_nil,false_imp_iff,implies_true,and_true]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun e he => ?_⟩
    have h : e.1 < 2*E.size+1 ∧ e.2.1 < 2*E.size+2 ∧ e.2.2 < 2*E.size+1 := ht _ he
    omega

theorem strict_mem : E.strictInput ∈ AutomatonReduction ↔ E.Solvable := by
  constructor
  · rintro ⟨I,k,eq,red⟩
    obtain ⟨rfl,same⟩ := List.cons.inj eq
    exact solvable_of_reducesTo ((E.unique_reduces _).mp (IncompleteDFA.code_injective same ▸ red))
  · exact fun h => ⟨_,_,rfl,(E.unique_reduces _).mpr h.reducesTo⟩

end Equations

/-- The two constant-length blocks can be indexed separately. -/
theorem ConstTime.list_strict {α : Type} {C : ConstTime α} {E : α → Equations}
    (size : C.Num fun a => (E a).size) (constants : C.Num fun a => (E a).constants)
    (function : C.Array fun a => (E a).function) (argument : C.Array fun a => (E a).argument)
    (value : C.Array fun a => (E a).value) : C.List fun a => (E a).strictInput.entries := by
  have fixed : C.List fun a => (List.range (E a).constants).flatMap fun c =>
      (Equations.fixedRow c).flatMap fun e => [e.1,e.2.1,e.2.2] := by
    refine .flatMap 6 constants (fun _ _ => rfl) fun i hi => ?_
    simp only [Equations.fixedRow,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append]
    const_time
  have spec : C.List fun a => (List.range (E a).size).flatMap fun i =>
      ((E a).specific i).flatMap fun e => [e.1,e.2.1,e.2.2] := by
    refine .flatMap 9 size (fun _ _ => rfl) fun i hi => ?_
    simp only [Equations.specific,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append]
    const_time
  simp only [Equations.strictInput,IncompleteDFA.code,Equations.uniqueDFA,Equations.automaton,
    List.flatMap_append,List.flatMap_assoc]
  const_time

namespace Scheme
variable {Λ A : Type} (S : Scheme Λ A) [DecidableEq Λ] [DecidableEq A]
theorem list_repeated_strict {α : Type} {C : ConstTime α} {D : α → ℕ} {given : α → ℕ → A → ℕ} (pos : ∀ a, 0 < D a)
    (small : ∀ a, ∀ i < D a, ∀ u, given a i u < D a) (hD : C.Num D)
    (hgiven : ∀ u ⦃i : α → ℕ⦄, C.Num i → C.Num fun a => given a (i a) u) :
    C.List fun a => (S.repeated (pos a) (small a)).strictInput.entries := by
  have select (G : α → ℕ → Λ × A × A → ℕ) (h : ∀ e ⦃i : α → ℕ⦄, C.Num i → C.Num fun a => G a (i a) e) :
      C.Array fun a ℓ => G a (ℓ % D a) (S.equation (ℓ / D a)) := fun ℓ hℓ =>
    ((hℓ.div hD).cases (F := fun a j => G a (ℓ a % D a) (S.equation j)) S.equations.length (fun _ _ => h _ (hℓ.mod hD))
      (h (S.equations.head S.nonempty) (hℓ.mod hD))).congr fun a => by split_ifs with lt <;> simp [equation, lt]
  have atom (u : A) ⦃i : α → ℕ⦄ (hi : C.Num i) : C.Num fun a => S.atomName (D a) (given a) (i a) u := by
    clear select
    unfold atomName
    const_time
  exact ConstTime.list_strict (hD.mul (C.const _)) hD
    (select (fun a i e => S.functionName (D a) i e.1) (by clear select; unfold functionName; const_time))
    (select (fun a i e => S.atomName (D a) (given a) i e.2.1) fun _ => atom _)
    (select (fun a i e => S.atomName (D a) (given a) i e.2.2) fun _ => atom _)
end Scheme

/-- Promise on the entire output domain, even on negative instances. -/
def StrictInput (x : Input) : Prop :=
  ∃ I : IncompleteDFA, ∃ k, x.entries = k :: I.code ∧ Proper I k ∧
    I.transitions.Pairwise Equations.newKey

def StrictReduction (L : Language) : Prop :=
  ∃ f : Input → Input, (∀ x, StrictInput (f x)) ∧
    (∀ x, x ∈ L ↔ f x ∈ AutomatonReduction) ∧ Affords Input.length (fun x => (f x).length) ∧
    Listed Input.entries Input.length fun x => (f x).entries

open Gadgets in
theorem constructed_savings (e : OnAdditionRAM.Term) {D : ℕ} {data : ℕ → Gadgets.Atom → ℕ}
    (pos : 0 < D) (small : ∀ i < D, ∀ u, data i u < D) :
    let E := (scheme e).repeated pos small
    38 * E.automaton.transitions.length ≤
      100 * (E.automaton.transitions.length - E.uniqueDFA.transitions.length) := by
  intro E
  refine E.redundant_fraction (scheme e).equations.length ?_ rfl
  simp only [scheme, List.length_cons, List.length_append, List.length_map]
  have : allTables.length = 8 := rfl
  omega

#print axioms constructed_savings

open Gadgets in
/-- Every language in `NTIME(n)` reduces to the reduction of automata. The automata have `Θ(n)` states and letters. -/
theorem reduces_strict {L : Language} (mem : L ∈ NTIME fun n => n) : StrictReduction L := by
  obtain ⟨checks⟩ := OnAdditionRAM.nonempty_additiveChecks mem
  -- The values of the term are at most `B n < r²`.
  obtain ⟨B, hB⟩ : ∃ B, B = (checks.term.weight + 1) * (checks.M + checks.K + 1) := ⟨_, rfl⟩
  let r (x : Input) := (B * x.length).sqrt + 1
  have room (x : Input) : B * x.length < r x * r x := Nat.lt_succ_sqrt _
  have room' (x : Input) : checks.term.weight + checks.K * x.length + x.length < r x * r x := by
    refine lt_of_le_of_lt ?_ (room x)
    have := Nat.le_mul_of_pos_right checks.term.weight (show 0 < x.length from Nat.zero_lt_of_lt x.two_le)
    simp only [hB, add_mul, mul_add, one_mul, mul_one]
    omega
  let E (x : Input) := (scheme checks.term).repeated (D := range (r x)) (given := given x (r x) checks.K)
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (given_lt (Nat.lt_of_add_left_lt (room' x)))
  refine ⟨fun x => (E x).strictInput, fun x => ⟨_,_,rfl,(E x).unique_proper,(E x).unique_keys⟩, fun x => ?correct, ?short, ?fast⟩
  case correct =>
    refine .trans ?_ ((E x).strict_mem.trans (Scheme.solvable_repeated_iff ..)).symm
    exact ⟨solvable_of_mem checks (by rw [← mul_assoc, ← hB]; exact room x), mem_of_solvable checks (room' x)⟩
  case short =>
    obtain ⟨copy, size⟩ : ∃ copy, ∀ x, (E x).size = range (r x) * copy := ⟨_, fun _ => rfl⟩
    refine ⟨15 * (16 * B + 9) * copy + 6, fun x => ?_⟩
    have linear : range (r x) ≤ (16 * B + 9) * (x.length + 1) := by
      simp only [range, r]
      linarith [Nat.sqrt_le (B * x.length), Nat.le_mul_self (B * x.length).sqrt, B.zero_le, x.length.zero_le]
    change (E x).uniqueDFA.code.length + 1 ≤ _
    refine Nat.le_trans (Nat.succ_le_succ (E x).short_code) ?_
    rw [Equations.length_code, size]
    linarith [Nat.mul_le_mul_right copy linear, x.length.zero_le]
  case fast =>
    have hx := listed_input Input.entries Input.length
    have hr : Computed Input.entries Input.length r :=
      (Computed.sqrt (f := fun x : Input => B * x.length) (by const_time)
        ⟨B, fun _ => (Nat.sqrt_le_self _).trans (Nat.mul_le_mul_left B (Nat.le_succ _))⟩).add (ConstTime.const _ 1)
    exact (scheme checks.term).list_repeated_strict _ _ (by const_time) fun u _ hi => num_given hx hr hi u

/-- Correctness and running time are both required only on strict inputs. -/
def EasyOnStrict : Prop :=
  ∃ (M : Machine) (T : ℕ → ℕ), (∀ x : Input, StrictInput x →
    M.Outputs x.entries (verdict (x ∈ AutomatonReduction)) (T x.length)) ∧
    (fun n => (T n : ℝ)) =o[Filter.atTop] fun n : ℕ => n * √(logStar n)

variable {L : Language}
theorem StrictReduction.eventuallyEasy (h : StrictReduction L) (easy : EasyOnStrict) : EventuallyEasy L := by
  obtain ⟨M', F, decides, small⟩ := easy
  obtain ⟨f, strict, reduces, ⟨K, short⟩, listed⟩ := h
  obtain ⟨G, small, covers⟩ := Small.stretch small K
  obtain ⟨M, C, outputs⟩ := (decided_of_outputs (T := fun x => G x.length) (fun x => decides (f x) (strict x))
    (listed.mono (.of_le fun x => (covers _).1)) (.of_le fun x => (covers _).2 _ (short x))).exists_machine
  refine ⟨M, fun n => C * 3 * G n, 0, small.const_mul _, fun x _ => ?_⟩
  rw [reduces x]
  refine (outputs x).mono ((Nat.mul_le_mul_left C ?_).trans_eq (mul_assoc ..).symm)
  rw [x.scale_eq]
  linarith [(covers x.length).1, x.length.log2_le_self, show 2 ≤ x.length from x.two_le]

theorem strict_lower_bound : ¬ EasyOnStrict :=
  let ⟨_,mem,hard⟩ := exists_hard
  fun easy => hard ((reduces_strict mem).eventuallyEasy easy)

theorem strengthened_natural_problem :
    AutomatonReduction ∈ (NTIME fun n => n) ∧ ¬ EasyOnStrict :=
  ⟨automatonReduction_mem_NTIME,strict_lower_bound⟩

#print axioms Equations.unique_reduces
#print axioms Equations.strict_mem
#print axioms reduces_strict
#print axioms strengthened_natural_problem
end RamLinearTime
