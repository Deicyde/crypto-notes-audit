import Mathlib

/- One block of three left and three right vertices. The even permutations
   are rotations of the three column indices, and the odd permutations are
   reflections. The sign of a determinant term includes the permutation sign.
   The geometric argument for consistent signs is separate. -/
namespace Audit154

abbrev Code := Bool × Fin 3

def column (p : Code) (i : Fin 3) : Fin 3 :=
  if p.1 then p.2 - i else p.2 + i

theorem code_permutations : ∀ p : Code,
    (∀ i j, column p i = column p j → i = j) ∧ (∀ j, ∃ i, column p i = j) := by
  decide

theorem code_distinct : ∀ p q : Code,
    column p 0 = column q 0 → column p 1 = column q 1 → p = q := by
  decide

def detTerm (s : Fin 3 → Fin 3 → ℤ) (p : Code) : ℤ :=
  (if p.1 then -1 else 1) * s 0 (column p 0) * s 1 (column p 1) * s 2 (column p 2)

/-- The same sign on each occurrence of a given edge and one common
    determinant sign for the witnesses in this block. -/
def Coherent (A : Finset Code) : Prop :=
  ∃ (s : Fin 3 → Fin 3 → ℤ) (δ : ℤ), (∀ i j, s i j ^ 2 = 1) ∧ δ ^ 2 = 1 ∧
    ∀ p ∈ A, detTerm s p = δ

/-- Shared-edge consistency suffices even if signs were initially assigned
    separately on the six witnesses. Unused edges can be given either sign. -/
theorem coherent_of_local (A : Finset Code) (v : Code → Fin 3 → ℤ)
    (hv : ∀ p ∈ A, ∀ i, v p i ^ 2 = 1)
    (glue : ∀ p ∈ A, ∀ q ∈ A, ∀ i, column p i = column q i → v p i = v q i)
    (δ : ℤ) (hd : δ ^ 2 = 1)
    (same : ∀ p ∈ A, (if p.1 then -1 else 1) * v p 0 * v p 1 * v p 2 = δ) :
    Coherent A := by
  have selectSign (i j : Fin 3) : ∃ z : ℤ, z ^ 2 = 1 ∧ ∀ p ∈ A, column p i = j → z = v p i := by
    by_cases used : ∃ p ∈ A, column p i = j
    · obtain ⟨p, hp, e⟩ := used
      exact ⟨v p i, hv p hp i, fun q hq f => glue p hp q hq i (e.trans f.symm)⟩
    · exact ⟨1, by norm_num, fun p hp e => (used ⟨p, hp, e⟩).elim⟩
  choose s spec using selectSign
  refine ⟨s, δ, fun i j => (spec i j).1, hd, ?_⟩
  intro p hp
  have row (i : Fin 3) : s i (column p i) = v p i := (spec i _).2 p hp rfl
  rw [detTerm, row, row, row]
  exact same p hp

/-- Every edge appears twice, whereas exactly three permutations are odd. -/
theorem six_product (s : Fin 3 → Fin 3 → ℤ) (hs : ∀ i j, s i j ^ 2 = 1) :
    detTerm s (false, 0) * detTerm s (false, 1) * detTerm s (false, 2) *
      detTerm s (true, 0) * detTerm s (true, 1) * detTerm s (true, 2) = -1 := by
  calc
    _ = -(s 0 0 ^ 2 * s 0 1 ^ 2 * s 0 2 ^ 2 * s 1 0 ^ 2 * s 1 1 ^ 2 *
          s 1 2 ^ 2 * s 2 0 ^ 2 * s 2 1 ^ 2 * s 2 2 ^ 2) := by
      change
        (1 * s 0 0 * s 1 1 * s 2 2) * (1 * s 0 1 * s 1 2 * s 2 0) *
        (1 * s 0 2 * s 1 0 * s 2 1) * (-1 * s 0 0 * s 1 2 * s 2 1) *
        (-1 * s 0 1 * s 1 0 * s 2 2) * (-1 * s 0 2 * s 1 1 * s 2 0) = _
      ring
    _ = -1 := by simp [hs]

theorem at_most_five {A : Finset Code} (h : Coherent A) : A.card ≤ 5 := by
  obtain ⟨s, δ, hs, hd, same⟩ := h
  by_contra! many
  have full : A = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    simpa [Code] using (show 6 ≤ A.card from many)
  have term (p : Code) : detTerm s p = δ := same p (by rw [full]; exact Finset.mem_univ _)
  have prod := six_product s hs
  simp only [term] at prod
  have one : δ * δ * δ * δ * δ * δ = 1 := by
    calc
      _ = (δ ^ 2) ^ 3 := by ring
      _ = 1 := by rw [hd, one_pow]
  rw [one] at prod
  norm_num at prod

/-- Each block must have its own consistent determinant sign. Constancy of
    just the product of the signs would be a weaker condition. -/
theorem product_bound {k : ℕ} (A : Finset (Fin k → Code))
    (h : ∀ i, Coherent (A.image fun p => p i)) : A.card ≤ 5 ^ k := by
  let B (i : Fin k) := A.image fun p => p i
  let embed : ↥A → (i : Fin k) → ↥(B i) :=
    fun p i => ⟨p.1 i, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
  have inj : Function.Injective embed := by
    intro p q e
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun e i)
  have size := Fintype.card_le_of_injective embed inj
  rw [Fintype.card_coe, Fintype.card_pi] at size
  refine size.trans ?_
  calc
    _ ≤ ∏ _i : Fin k, (5 : ℕ) := by
      refine Finset.prod_le_prod ?_
      intro i _
      rw [Fintype.card_coe]
      exact at_most_five (h i)
    _ = 5 ^ k := by simp

/-- Covering all independent block choices requires at least (6/5)^k
    families, even if different families use different signs. -/
theorem cover_bound {k : ℕ} {J : Type} [Fintype J] (A : J → Finset (Fin k → Code))
    (h : ∀ j i, Coherent ((A j).image fun p => p i))
    (cover : ∀ p, ∃ j, p ∈ A j) : 6 ^ k ≤ Fintype.card J * 5 ^ k := by
  have sub : (Finset.univ : Finset (Fin k → Code)) ⊆ Finset.univ.biUnion A := by
    intro p _
    obtain ⟨j, hj⟩ := cover p
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
  have bound := (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun j _ => product_bound (A j) (h j)))
  simpa [Code, Fintype.card_fun] using bound

#print axioms code_permutations
#print axioms code_distinct
#print axioms coherent_of_local
#print axioms six_product
#print axioms at_most_five
#print axioms product_bound
#print axioms cover_bound
end Audit154
