import Source

/-!
A size control for Note 192, Theorem 1.2. Reserve the first d names,
then index the other names in order of occurrence on the left.
No search through unused integers is needed to relabel a given equation.
-/

namespace Audit192
open WordEquations

variable {α : Type}

abbrev CE := ConstrainedEquation

def left (I : CE α) := occurrences I.equation.left

def rest (d : Nat) (L : List Nat) := L.filter fun i => decide (d ≤ i)

def number (d : Nat) (L : List Nat) (i : Nat) : Nat :=
  if i < d then i else d + (rest d L).idxOf i

def back (d : Nat) (L : List Nat) (i : Nat) : Nat :=
  if i < d then i else (rest d L).getD (i-d) 0

def changeNames (r : Nat → Nat) (I : CE α) : CE α :=
  ⟨rename r I.equation, I.constraints.map (AffineForm.rename r)⟩

def dense (d : Nat) (I : CE α) := changeNames (number d (left I)) I

theorem fixed {i d : Nat} (L : List Nat) (h : i < d) :
    number d L i = i ∧ back d L i = i := by simp [number, back, h]

theorem inverse (d : Nat) {L : List Nat} {i : Nat} (hi : i ∈ L) :
    back d L (number d L i) = i := by
  by_cases h : i < d
  · rw [(fixed L h).1, (fixed L h).2]
  have mem : i ∈ rest d L := List.mem_filter.mpr ⟨hi, decide_eq_true (by omega)⟩
  have bound := List.idxOf_lt_length_of_mem mem
  rw [number, ite_eq_right h, back, ite_eq_right (by omega : ¬ d + (rest d L).idxOf i < d),
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound,
    Option.getD_some, List.getElem_idxOf bound]

private theorem counts (d : Nat) (L : List Nat) :
    (L.filter (fun i => decide (i < d))).length + (rest d L).length = L.length := by
  unfold rest
  induction L with
  | nil => rfl
  | cons n l ih =>
    by_cases h : n < d
    · simp only [List.filter_cons, decide_eq_true h, decide_eq_false (Nat.not_le.mpr h),
        ite_true, Bool.false_eq_true, ite_false, List.length_cons]
      omega
    · simp only [List.filter_cons, decide_eq_false h, decide_eq_true (Nat.le_of_not_lt h),
        ite_true, Bool.false_eq_true, ite_false, List.length_cons]
      omega

theorem bound {d i : Nat} {L : List Nat} (initial : ∀ j < d, j ∈ L) (hi : i ∈ L) :
    number d L i < L.length := by
  have inc : List.range d ⊆ L.filter (fun j => decide (j < d)) := by
    intro j h
    have hj := List.mem_range.mp h
    exact List.mem_filter.mpr ⟨initial _ hj, decide_eq_true hj⟩
  have low := List.nodup_range.length_le_of_subset inc
  rw [List.length_range] at low
  have cnt := counts d L
  unfold number
  split
  · omega
  · have mem : i ∈ rest d L := List.mem_filter.mpr ⟨hi, decide_eq_true (by omega)⟩
    have := List.idxOf_lt_length_of_mem mem
    omega

private theorem occ (r : Nat → Nat) (E : Pattern α) :
    occurrences (renameVars r E) = (occurrences E).map r := by
  induction E with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | inl => exact ih
    | inr i => exact congrArg (List.cons (r i)) ih

private theorem sub (r : Nat → Nat) (E : Pattern α) (σ : Nat → List α) :
    substitute σ (renameVars r E) = substitute (fun i => σ (r i)) E := by
  induction E with
  | nil => rfl
  | cons a l ih => cases a <;> simp_all [substitute, renameVars, letter, var]

private theorem locality {E : Pattern α} {σ τ : Nat → List α}
    (same : ∀ i ∈ occurrences E, σ i = τ i) : substitute σ E = substitute τ E := by
  induction E with
  | nil => rfl
  | cons a l ih => cases a <;> simp_all [occurrences, substitute]

private theorem vars (r : Nat → Nat) (I : CE α) :
    (changeNames r I).equation.variables = I.equation.variables.map r := by
  simp only [changeNames, rename, WordEquation.variables, occ, List.map_append]

theorem pull (r : Nat → Nat) (I : CE α) (σ : Nat → List α) :
    (changeNames r I).IsSolution σ ↔ I.IsSolution (fun i => σ (r i)) := by
  simp only [changeNames, rename, ConstrainedEquation.IsSolution, WordEquation.IsSolution,
    sub, List.forall_mem_map, AffineForm.eval, AffineForm.rename, List.map_map, Function.comp_def]

private theorem onLeft {I : CE α} (h : I.IsStrictlyRegular) {i : Nat}
    (m : i ∈ I.equation.variables) : i ∈ left I := by
  rcases List.mem_append.mp m with l|r
  · exact l
  · exact h.1.2.mem_iff.mpr r

private theorem distinct {L : List Nat} {r b : Nat → Nat} (nd : L.Nodup)
    (inv : ∀ i ∈ L, b (r i) = i) : (L.map r).Nodup := by
  induction L with
  | nil => exact .nil
  | cons i L ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih nd.2 (fun j m => inv j (List.mem_cons_of_mem _ m))⟩
    intro bad
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp bad
    have e := congrArg b eq
    rw [inv j (List.mem_cons_of_mem _ hj), inv i (List.mem_cons_self ..)] at e
    exact nd.1 (e ▸ hj)

theorem strict (d : Nat) {I : CE α} (h : I.IsStrictlyRegular) :
    (dense d I).IsStrictlyRegular := by
  let r := number d (left I)
  constructor
  · change (occurrences (renameVars r I.equation.left)).Nodup ∧
      (occurrences (renameVars r I.equation.left)).Perm (occurrences (renameVars r I.equation.right))
    rw [occ, occ]
    exact ⟨distinct (b := back d (left I)) h.1.1 (fun _ hi => inverse d hi), h.1.2.map r⟩
  · intro f hf t ht
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    unfold dense
    rw [vars]
    exact List.mem_map.mpr ⟨_, h.2 g hg s hs, rfl⟩

#print axioms inverse
#print axioms bound
#print axioms pull
#print axioms strict

theorem push (d : Nat) {I : CE α} (h : I.IsStrictlyRegular) {σ : Nat → List α}
    (sol : I.IsSolution σ) :
    (dense d I).IsSolution (fun i => σ (back d (left I) i)) := by
  let L := left I
  let τ := fun i => σ (back d L (number d L i))
  have agrees : ∀ i ∈ I.equation.variables, τ i = σ i :=
    fun _ m => congrArg σ (inverse d (onLeft h m))
  apply (pull _ _ _).mpr
  change I.IsSolution τ
  constructor
  · unfold WordEquation.IsSolution
    rw [locality (σ := τ) (τ := σ) (E := I.equation.left)
        (fun i m => agrees _ (List.mem_append.mpr (.inl m))),
      locality (σ := τ) (τ := σ) (E := I.equation.right)
        (fun i m => agrees _ (List.mem_append.mpr (.inr m)))]
    exact sol.1
  · intro f hf
    have eq : f.terms.map (fun t => t.1 * ((τ t.2).length : Int)) =
        f.terms.map (fun t => t.1 * ((σ t.2).length : Int)) := by
      apply List.map_congr_left
      intro t ht
      rw [agrees _ (h.2 _ hf t ht)]
    change (f.terms.map (fun t => t.1 * ((τ t.2).length : Int))).sum + f.const = 0
    rw [eq]
    exact sol.2 _ hf

theorem projection {d : Nat} {I : CE α} (h : I.IsStrictlyRegular)
    (P : (Fin d → List α) → Prop) :
    (∃ τ, (dense d I).IsSolution τ ∧ P (fun i => τ i.val)) ↔
    (∃ σ, I.IsSolution σ ∧ P (fun i => σ i.val)) := by
  constructor
  · rintro ⟨τ, sol, ok⟩
    refine ⟨_, (pull _ _ _).mp sol, ?_⟩
    have e : (fun i : Fin d => τ (number d (left I) i.val)) = (fun i => τ i.val) :=
      funext fun i => congrArg τ (fixed _ i.isLt).1
    rwa [e]
  · rintro ⟨σ, sol, ok⟩
    refine ⟨_, push d h sol, ?_⟩
    have e : (fun i : Fin d => σ (back d (left I) i.val)) = (fun i => σ i.val) :=
      funext fun i => congrArg σ (fixed _ i.isLt).2
    rwa [e]

theorem all_names {d : Nat} {I : CE α} (h : I.IsStrictlyRegular)
    (first : ∀ i < d, i ∈ I.equation.variables) :
    (∀ i < d, i ∈ (dense d I).equation.variables) ∧
    (∀ i ∈ (dense d I).equation.variables, i < (left I).length) ∧
    (∀ f ∈ (dense d I).constraints, ∀ t ∈ f.terms, t.2 < (left I).length) := by
  have small : ∀ i ∈ (dense d I).equation.variables, i < (left I).length := by
    intro i hi
    unfold dense at hi
    rw [vars] at hi
    obtain ⟨j, m, rfl⟩ := List.mem_map.mp hi
    exact bound (fun k hk => onLeft h (first k hk)) (onLeft h m)
  refine ⟨?_, small, fun f hf t ht => small _ ((strict d h).2 f hf t ht)⟩
  intro i hi
  unfold dense
  rw [vars]
  exact List.mem_map.mpr ⟨_, first i hi, (fixed _ hi).1⟩

/-- The full tuple conclusion of Theorem 1.2 is unchanged for any target set of zeros. -/
theorem exact_lengths {d : Nat} {I : CE α} (h : I.IsStrictlyRegular)
    (Z : (Fin d → Nat) → Prop)
    (exactly : ∀ x, (∃ σ, I.IsSolution σ ∧ ∀ i : Fin d, (σ i.val).length = x i) ↔ Z x) :
    ∀ x, (∃ τ, (dense d I).IsSolution τ ∧ ∀ i : Fin d, (τ i.val).length = x i) ↔ Z x :=
  fun x => (projection (d := d) h (fun words => ∀ i, (words i).length = x i)).trans (exactly x)

#print axioms push
#print axioms projection
#print axioms all_names
#print axioms exact_lengths
end Audit192
