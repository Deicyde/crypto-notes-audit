import Normal
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! A restriction on centralizers in the projective special linear group of degree two. -/
namespace WallFinite.Central
open Matrix
open scoped MatrixGroups

variable {K : Type} [Field K]

/-- Every matrix commuting with a nonscalar matrix Z is a linear combination
of Z and the identity. We clear the common nonzero denominator. -/
theorem matrix_span {U Z : Matrix (Fin 2) (Fin 2) K}
    (hz : ∀ r : K, Matrix.scalar (Fin 2) r ≠ Z) (hu : U * Z = Z * U) :
    ∃ k m n : K, k ≠ 0 ∧ k • U = m • Z + n • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have e (i j : Fin 2) :
      U i 0 * Z 0 j + U i 1 * Z 1 j = Z i 0 * U 0 j + Z i 1 * U 1 j := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A i j) hu
  have h : ∃ k m : K, k ≠ 0 ∧ k * U 0 1 = m * Z 0 1 ∧ k * U 1 0 = m * Z 1 0 ∧
      k * (U 0 0 - U 1 1) = m * (Z 0 0 - Z 1 1) := by
    by_cases h01 : Z 0 1 = 0
    · by_cases h10 : Z 1 0 = 0
      · have ne : Z 0 0 - Z 1 1 ≠ 0 := by
          intro he
          apply hz (Z 0 0)
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.scalar_apply, h01, h10, sub_eq_zero.mp he]
        refine ⟨_, U 0 0 - U 1 1,ne,?_,?_,mul_comm _ _⟩
        · linear_combination -e 0 1
        · linear_combination e 1 0
      · refine ⟨_,U 1 0,h10,?_,mul_comm _ _,?_⟩
        · linear_combination e 0 0
        · linear_combination -e 1 0
    · refine ⟨_,U 0 1,h01,mul_comm _ _,?_,?_⟩
      · linear_combination -e 0 0
      · linear_combination e 0 1
  obtain ⟨k,m,hk,h01,h10,hd⟩ := h
  refine ⟨k,m,k * U 1 1 - m * Z 1 1,hk,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10]
  · linear_combination hd

theorem matrix_centralizer {U V Z : Matrix (Fin 2) (Fin 2) K}
    (hz : ∀ r : K, Matrix.scalar (Fin 2) r ≠ Z)
    (hu : U * Z = Z * U) (hv : V * Z = Z * V) : U * V = V * U := by
  obtain ⟨k,m,n,hk,eq⟩ := matrix_span hz hu
  apply (smul_right_inj hk).mp
  rw [← smul_mul_assoc, ← mul_smul_comm, eq, add_mul, mul_add, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one, hv]

/-- The center of SL(2,K) has exponent dividing two, also in characteristic two. -/
theorem center_square {C : SL(2,K)} (hc : C ∈ Subgroup.center SL(2,K)) : C ^ 2 = 1 := by
  obtain ⟨r,hr,h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  rw [Fintype.card_fin] at hr
  apply Subtype.ext
  change ((C^2 : SL(2,K)) : Matrix (Fin 2) (Fin 2) K) = ((1 : SL(2,K)) : Matrix (Fin 2) (Fin 2) K)
  rw [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_one, ← h, ← map_pow, hr, map_one]

theorem lift_commutes {G : Type} [Group G]
    (exp : ∀ c ∈ Subgroup.center G, c ^ 2 = 1) (U Z : G)
    (h3 : U^3 ∈ Subgroup.center G) (h : (Z * U)⁻¹ * (U * Z) ∈ Subgroup.center G) :
    U * Z = Z * U := by
  let c := (Z * U)⁻¹ * (U * Z)
  have hc : c * c = 1 := (pow_two c).symm.trans (exp _ h)
  have he : U * Z = Z * U * c := (mul_inv_cancel_left _ _).symm
  have e : c * U = U * c := (Subgroup.mem_center_iff.mp h U).symm
  have h2 : U^2 * Z = Z * U^2 := by
    calc
      _ = U * (U * Z) := by rw [pow_two,mul_assoc]
      _ = U * (Z * U * c) := by rw [he]
      _ = U * Z * U * c := by simp only [mul_assoc]
      _ = Z * U * c * U * c := by rw [he]
      _ = Z * U * (c * U) * c := by simp only [mul_assoc]
      _ = Z * U^2 := by rw [e,pow_two]; simp only [mul_assoc, hc, mul_one]
  have e3 := Subgroup.mem_center_iff.mp h3 Z
  rw [pow_succ U 2,← mul_assoc,h2.symm,mul_assoc,mul_assoc] at e3
  exact (mul_left_cancel e3).symm

/-- The cube condition concerns projective classes. The conclusion holds
already for arbitrary determinant-one lifts. -/
theorem sl_centralizer (U V Z : SL(2,K)) (hz : Z ∉ Subgroup.center SL(2,K))
    (hu : U ^ 3 ∈ Subgroup.center SL(2,K)) (hv : V ^ 3 ∈ Subgroup.center SL(2,K))
    (huz : (Z * U)⁻¹ * (U * Z) ∈ Subgroup.center SL(2,K))
    (hvz : (Z * V)⁻¹ * (V * Z) ∈ Subgroup.center SL(2,K)) : U * V = V * U := by
  have exp : ∀ c ∈ Subgroup.center SL(2,K), c ^ 2 = 1 := fun _ hc => center_square hc
  have ne : ∀ r : K, Matrix.scalar (Fin 2) r ≠ Z := by
    intro r e
    apply hz
    apply Subgroup.mem_center_iff.mpr
    intro A
    apply Subtype.ext
    simpa only [SpecialLinearGroup.coe_mul, ← e] using!
      (Matrix.scalar_commute (n := Fin 2) r (Commute.all r)
        (A : Matrix (Fin 2) (Fin 2) K)).symm.eq
  apply Subtype.ext
  exact matrix_centralizer ne (congrArg Subtype.val (lift_commutes exp U Z hu huz))
    (congrArg Subtype.val (lift_commutes exp V Z hv hvz))

/-- Elements with cube one centralizing the same nonidentity element of
PSL(2,K) commute. No restriction on field size or characteristic. -/
theorem psl_centralizer (u v z : PSL(2,K)) (hz : z ≠ 1)
    (hu : u ^ 3 = 1) (hv : v ^ 3 = 1)
    (huz : u * z = z * u) (hvz : v * z = z * v) : u * v = v * u := by
  let C := Subgroup.center SL(2,K)
  obtain ⟨U,rfl⟩ := QuotientGroup.mk'_surjective C u
  obtain ⟨V,rfl⟩ := QuotientGroup.mk'_surjective C v
  obtain ⟨Z,rfl⟩ := QuotientGroup.mk'_surjective C z
  rw [← map_pow] at hu hv
  rw [← map_mul, ← map_mul] at huz hvz
  rw [← map_mul, ← map_mul]
  exact congrArg (QuotientGroup.mk' C) (sl_centralizer U V Z
    (fun h => hz ((QuotientGroup.eq_one_iff Z).mpr h))
    ((QuotientGroup.eq_one_iff (N:=C) _).mp hu)
    ((QuotientGroup.eq_one_iff (N:=C) _).mp hv)
    (QuotientGroup.eq.mp huz.symm) (QuotientGroup.eq.mp hvz.symm))

theorem psl_product_cube (u v : PSL(2,K)) (hu : u ^ 3 = 1) (hv : v ^ 3 = 1)
    (huz : u * (u*v)^3 = (u*v)^3 * u) (hvz : v * (u*v)^3 = (u*v)^3 * v) :
    (u*v)^3 = 1 := by
  by_contra hz
  have h : Commute u v := psl_centralizer u v _ hz hu hv huz hvz
  exact hz (by rw [h.mul_pow, hu, hv, one_mul])

open RelationGap

/-- Applied to the presentation of the paper. Every homomorphism to
PSL(2,K) kills each generator other than the stable letter. -/
theorem psl_image (f : G →* PSL(2,K)) :
    f F.a = 1 ∧ f F.b = 1 ∧ f F.u = 1 ∧ f F.v = 1 := by
  have h := WallAudit.Normal.image f
  have ha := (WallAudit.Normal.conjugate h).mp
    (psl_product_cube _ _ h.powers.2.1 h.powers.2.2.1 h.central.1.symm h.central.2.symm)
  have hb : f F.b = 1 := by
    have e := h.first
    simp only [ha, one_mul, mul_one] at e
    exact mul_eq_left.mp e.symm
  have hu : f F.u = 1 := by rw [h.join, ha, hb, inv_one, one_mul]
  have hv : f F.v = 1 := by
    have e := h.second
    simp only [hu, one_mul, mul_one] at e
    exact mul_eq_left.mp e.symm
  exact ⟨ha,hb,hu,hv⟩

#print axioms matrix_span
#print axioms matrix_centralizer
#print axioms center_square
#print axioms lift_commutes
#print axioms sl_centralizer
#print axioms psl_centralizer
#print axioms psl_product_cube
#print axioms psl_image

end WallFinite.Central
