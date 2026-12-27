import Std
import Shared.ProofSystems.FregeDepth

/-!
Two-variable premises and a width-two resolution closure.
Uses the shared formula, literal, clause and satisfiability definitions.
The subsequent fixed Frege compilation and counting bounds are written arguments.
-/
namespace Four171
open ProofSystems ProofSystems.Frege
abbrev Fn := Formula Nat
abbrev Asgn := Nat → Bool
abbrev Cl := Clause Nat

/-- Occurrences, with their multiplicities. -/
def names : Fn → List Nat
  | .var v => [v]
  | .const _ => []
  | .not a => names a
  | .and a b | .or a b | .imp a b => names a ++ names b

theorem occurrences (a : Fn) : 2 * (names a).length ≤ a.size + 1 := by
  induction a <;> simp only [names, Formula.size, List.length_nil, List.length_cons,
    List.length_append] <;> omega

theorem two {a : Fn} (h : a.size ≤ 4) : (names a).length ≤ 2 := by
  have := occurrences a
  omega

theorem depends (a : Fn) (x y : Asgn) (h : ∀ v ∈ names a, x v = y v) :
    a.eval x = a.eval y := by
  induction a with
  | var v => exact h v List.mem_cons_self
  | const _ => rfl
  | not _ ih => simp only [Formula.eval, ih h]
  | and _ _ ia ib | or _ _ ia ib | imp _ _ ia ib =>
    simp only [names, List.mem_append] at h
    simp only [Formula.eval, ia (fun v hv => h v (.inl hv)), ib (fun v hv => h v (.inr hv))]

/-- The clause forbids one false row of a formula's truth table. -/
def block (a : Fn) (x : Asgn) : Cl := (names a).map (fun v => (v, !x v))

theorem narrow {a : Fn} (h : a.size ≤ 4) (x : Asgn) : (block a x).length ≤ 2 := by
  simpa only [block, List.length_map] using two h

theorem rows (a : Fn) (x : Asgn) :
    a.eval x = true ↔ ∀ y : Asgn, a.eval y = false → (block a y).Holds x := by
  constructor
  · intro yes y no
    refine Classical.byContradiction fun misses => ?_
    have same : a.eval x = a.eval y := by
      apply depends
      intro v hv
      have diff : x v ≠ !y v := fun e => misses ⟨_, List.mem_map.mpr ⟨v,hv,rfl⟩,e⟩
      cases e : x v <;> cases f : y v <;> simp_all
    rw [yes,no] at same
    contradiction
  · intro all
    cases e : a.eval x with
    | true => rfl
    | false =>
      obtain ⟨l, mem, good⟩ := all x e
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
      change x v = !x v at good
      cases eq : x v <;> simp [eq] at good

variable {Φ : CNF Nat} {C A B : Cl} {v : Nat} {l : Literal Nat}

/-- Only unit and binary clauses are needed, along with the empty clause.
    Keeping both orders avoids any convention about sorting clauses. -/
inductive Reach (Φ : CNF Nat) : Cl → Prop
  | input {C : Cl} (mem : C ∈ Φ) (width : C.length ≤ 2) : Reach Φ C
  | swap {l r : Literal Nat} : Reach Φ [l,r] → Reach Φ [r,l]
  | contract {l : Literal Nat} : Reach Φ [l,l] → Reach Φ [l]
  | resolve {v : Nat} {A B : Cl} : Reach Φ ((v,true) :: A) →
      Reach Φ ((v,false) :: B) → Reach Φ (A ++ B)

theorem width (p : Reach Φ C) : C.length ≤ 2 := by
  induction p with
  | input _ h => exact h
  | swap | contract => simp
  | resolve _ _ a b =>
    simp only [List.length_cons, List.length_append] at *
    omega

theorem expose (p : Reach Φ C) (mem : l ∈ C) :
    ∃ R : Cl, R.length ≤ 1 ∧ Reach Φ (l :: R) ∧ ∀ r ∈ R, r ∈ C ∧ r ≠ l := by
  have w := width p
  match C with
  | [] => cases mem
  | [a] =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨[], by decide, p, by simp⟩
  | [a,b] =>
    rcases List.mem_cons.mp mem with rfl | e
    · by_cases h : b = l
      · subst b
        exact ⟨[], by decide, .contract p, by simp⟩
      · exact ⟨[b], Nat.le_refl _, p, by simp [h]⟩
    · obtain rfl := List.mem_singleton.mp e
      by_cases h : a = l
      · subst a
        exact ⟨[], by decide, .contract p, by simp⟩
      · exact ⟨[a], Nat.le_refl _, .swap p, by simp [h]⟩
  | _ :: _ :: _ :: _ => simp at w

/-- The partial assignment already falsifies every literal of C. -/
def conflict (seen : List Nat) (x : Asgn) (C : Cl) : Prop :=
  ∀ a ∈ C, a.1 ∈ seen ∧ x a.1 ≠ a.2

def viable (Φ : CNF Nat) (seen : List Nat) (x : Asgn) : Prop :=
  ∀ C, Reach Φ C → ¬ conflict seen x C

def put (x : Asgn) (v : Nat) (b : Bool) : Asgn := fun i => if i = v then b else x i

variable {seen : List Nat} {x : Asgn}

theorem pivot (b : Bool) (ok : viable Φ seen x)
    (bad : ¬viable Φ (v :: seen) (put x v b)) :
    ∃ R, Reach Φ ((v,!b) :: R) ∧ conflict seen x R := by
  classical
  obtain ⟨C, fail⟩ := Classical.not_forall.mp bad
  obtain ⟨p, badC⟩ := Classical.not_imp.mp fail
  have badC := Classical.byContradiction badC
  have cls (r : Literal Nat) (mem : r ∈ C) :
      r = (v, !b) ∨ r.1 ∈ seen ∧ x r.1 ≠ r.2 := by
    obtain ⟨i,d⟩ := r
    obtain ⟨s, f⟩ := badC (i,d) mem
    simp only [put, List.mem_cons] at s f
    by_cases e : i = v
    · subst i
      left
      cases b <;> cases d <;> simp_all
    · exact .inr ⟨s.resolve_left e, by simpa only [e, ↓reduceIte] using f⟩
  have key : (v,!b) ∈ C := by
    refine Classical.byContradiction fun no => ?_
    apply ok C p
    intro r mem
    exact (cls r mem).resolve_left (fun eq => no (eq ▸ mem))
  obtain ⟨R, _, q, rest⟩ := expose p key
  exact ⟨R, q, fun r hr => (cls r (rest r hr).1).resolve_left (rest r hr).2⟩

theorem extend (v : Nat) (ok : viable Φ seen x) :
    ∃ y, viable Φ (v :: seen) y := by
  classical
  by_cases a : viable Φ (v :: seen) (put x v false)
  · exact ⟨_, a⟩
  by_cases b : viable Φ (v :: seen) (put x v true)
  · exact ⟨_, b⟩
  obtain ⟨L, p, left⟩ := pivot false ok a
  obtain ⟨R, q, right⟩ := pivot true ok b
  exact (ok _ (.resolve p q) fun l mem =>
    (List.mem_append.mp mem).elim (left l) (right l)).elim

theorem complete (narrowInput : ∀ C ∈ Φ, C.length ≤ 2) (unsat : ¬Φ.Satisfiable) :
    Reach Φ [] := by
  classical
  refine Classical.byContradiction fun empty => ?_
  have extendAll (seen : List Nat) : ∃ x, viable Φ seen x := by
    induction seen with
    | nil =>
      refine ⟨fun _ => false, fun C p bad => ?_⟩
      cases C with
      | nil => exact empty p
      | cons l ls => exact List.not_mem_nil (bad l List.mem_cons_self).1
    | cons v _ ih =>
      obtain ⟨x, ok⟩ := ih
      exact extend v ok
  obtain ⟨x, ok⟩ := extendAll (Φ.flatMap (fun C => C.map Prod.fst))
  refine unsat ⟨x, fun C mem => ?_⟩
  refine Classical.byContradiction fun fails => ?_
  apply ok C (.input mem (narrowInput C mem))
  intro l hl
  exact ⟨List.mem_flatMap.mpr ⟨C, mem, List.mem_map.mpr ⟨l,hl,rfl⟩⟩,
    fun e => fails ⟨l,hl,e⟩⟩

/-- Every move is sound after a common disjunct is added. -/
theorem guarded (p : Reach Φ C) (x : Asgn) (D : Prop)
    (holds : ∀ E ∈ Φ, D ∨ E.Holds x) : D ∨ C.Holds x := by
  by_cases hit : D
  · exact .inl hit
  right
  induction p with
  | input mem _ => exact (holds _ mem).resolve_left hit
  | swap _ ih =>
    obtain ⟨a,m,h⟩ := ih
    exact ⟨a, (by simpa [or_comm] using m), h⟩
  | contract _ ih =>
    obtain ⟨a,m,h⟩ := ih
    exact ⟨a, by simpa using m, h⟩
  | resolve _ _ il ir =>
    obtain ⟨a,m,h⟩ := il
    obtain ⟨b,n,g⟩ := ir
    rcases List.mem_cons.mp m with rfl | m
    · rcases List.mem_cons.mp n with rfl | n
      · cases h.symm.trans g
      · exact ⟨b, List.mem_append.mpr (.inr n), g⟩
    · exact ⟨a, List.mem_append.mpr (.inl m), h⟩

/-- Every literal in the closure comes from an input clause. -/
theorem used (p : Reach Φ C) : ∀ a ∈ C, ∃ E ∈ Φ, a ∈ E := by
  induction p with
  | input m _ => exact fun _ h => ⟨_,m,h⟩
  | swap _ ih =>
    intro a mem
    exact ih a (by simpa [or_comm] using mem)
  | contract _ ih => exact fun a h => ih a (List.mem_cons_of_mem _ h)
  | resolve _ _ il ir =>
    intro a mem
    exact (List.mem_append.mp mem).elim
      (fun h => il a (List.mem_cons_of_mem _ h)) (fun h => ir a (List.mem_cons_of_mem _ h))

#print axioms occurrences
#print axioms two
#print axioms depends
#print axioms narrow
#print axioms rows
#print axioms width
#print axioms expose
#print axioms pivot
#print axioms extend
#print axioms complete
#print axioms guarded
#print axioms used
end Four171
