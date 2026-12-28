
namespace Model155
open Finset
open scoped Classical

variable {Y A U : Type} [Fintype U] (f : U → Y → A) (S : Finset Y)

/-- Seeds colliding on a particular pair, and words a seed passes on to
the next table. -/
noncomputable def clash (x y : Y) : Finset U := univ.filter fun a => f a x = f a y
noncomputable def remaining (a : U) : Finset Y :=
  S.filter fun x => ∃ y ∈ S.erase x, f a x = f a y

omit [Fintype U] in
theorem place_once (x : Y) (a : U) :
    x ∈ S ↔ (x ∈ S ∧ (∀ y ∈ S, f a x = f a y → x = y)) ∨ x ∈ remaining f S a := by
  constructor
  · intro hx
    by_cases h : ∀ y ∈ S, f a x = f a y → x = y
    · exact .inl ⟨hx,h⟩
    · push Not at h
      obtain ⟨y,hy,eq,ne⟩ := h
      exact .inr (mem_filter.mpr ⟨hx,y,mem_erase.mpr ⟨ne.symm,hy⟩,eq⟩)
  · rintro (⟨hx,_⟩ | h)
    · exact hx
    · exact (mem_filter.mp h).1

theorem pool_bound (x : Y) (L : Finset Y) (C : ℕ)
    (hc : 0 < C) (low : 16 * #L ≤ C)
    (pr : ∀ y ∈ L, C * #(clash f x y) ≤ Fintype.card U) :
    16 * #(L.biUnion (clash f x)) ≤ Fintype.card U := by
  apply Nat.le_of_mul_le_mul_left _ hc
  calc
    _ ≤ C * (16 * ∑ y ∈ L, #(clash f x y)) :=
      Nat.mul_le_mul_left C (Nat.mul_le_mul_left 16 card_biUnion_le)
    _ = 16 * ∑ y ∈ L, C * #(clash f x y) := by rw [Nat.mul_left_comm, ← mul_sum]
    _ ≤ 16 * ∑ _y ∈ L, Fintype.card U := Nat.mul_le_mul_left 16 (sum_le_sum pr)
    _ = 16 * #L * Fintype.card U := by rw [sum_const, smul_eq_mul, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ low

/-- Near and far partners use different estimates. They need not be
independent, and different words may use different sets of partners. -/
theorem per_point {R T : ℕ} (hr : 0 < R) (ht : 0 < T) (cap : #S ≤ R)
    (x : Y) (L : Finset Y) (small : 16 * #L ≤ T)
    (near : ∀ y ∈ L, T * #(clash f x y) ≤ Fintype.card U)
    (far : ∀ y ∈ S.erase x, y ∉ L → 16 * R * #(clash f x y) ≤ Fintype.card U) :
    8 * #{a | x ∈ remaining f S a} ≤ Fintype.card U := by
  let F := S.erase x \ L
  have hf : #F ≤ R := (card_le_card (sdiff_subset.trans (erase_subset _ _))).trans cap
  have c1 := pool_bound f x L T ht small near
  have c2 := pool_bound f x F (16 * R) (by omega) (Nat.mul_le_mul_left 16 hf)
    (fun y hy => far y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2)
  have sub : (univ.filter fun a => x ∈ remaining f S a) ⊆ L.biUnion (clash f x) ∪ F.biUnion (clash f x) := by
    intro a ha
    obtain ⟨_,y,hy,eq⟩ := mem_filter.mp (mem_filter.mp ha).2
    have e : a ∈ clash f x y := mem_filter.mpr ⟨mem_univ _,eq⟩
    by_cases h : y ∈ L
    · exact mem_union_left _ (mem_biUnion.mpr ⟨y,h,e⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,h⟩,e⟩)
  have cb := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem seed [Nonempty U] {R T : ℕ} (hr : 0 < R) (ht : 0 < T) (cap : #S ≤ R)
    (L : Y → Finset Y) (small : ∀ x ∈ S, 16 * #(L x) ≤ T)
    (near : ∀ x ∈ S, ∀ y ∈ L x, T * #(clash f x y) ≤ Fintype.card U)
    (far : ∀ x ∈ S, ∀ y ∈ S.erase x, y ∉ L x → 16 * R * #(clash f x y) ≤ Fintype.card U) :
    ∃ a, 8 * #(remaining f S a) ≤ R := by
  have count : ∑ a, #(remaining f S a) = ∑ x ∈ S, #{a | x ∈ remaining f S a} := by
    have atSeed (a : U) : #(remaining f S a) = ∑ x ∈ S, if x ∈ remaining f S a then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_one]
      congr 1
      ext x
      exact (and_iff_right_of_imp (fun h => (mem_filter.mp h).1)).symm.trans mem_filter.symm
    simp_rw [atSeed]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_one]
  by_contra no
  have gt : ∑ _a : U, R < ∑ a, 8 * #(remaining f S a) :=
    sum_lt_sum_of_nonempty univ_nonempty fun a _ => lt_of_not_ge fun h => no ⟨a,h⟩
  rw [← mul_sum, count, mul_sum] at gt
  have le : ∑ x ∈ S, 8 * #{a | x ∈ remaining f S a} ≤ ∑ _x ∈ S, Fintype.card U :=
    sum_le_sum fun x hx => per_point f S hr ht cap x (L x) (small x hx) (near x hx) (far x hx)
  have bad := gt.trans_le le
  rw [sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul, Nat.mul_comm] at bad
  exact Nat.not_lt_of_le (Nat.mul_le_mul_right _ cap) bad

#print axioms place_once
#print axioms pool_bound
#print axioms per_point
#print axioms seed
end Model155
