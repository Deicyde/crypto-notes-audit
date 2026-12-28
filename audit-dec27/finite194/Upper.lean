import Representation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.Coset.Card

/-! A finite quotient detecting the specified generator, with an explicit upper bound. -/
namespace WallFinite.Upper
open RelationGap Detect194

local notation "K" => ZMod 3
local notation "L" => Detect194.Aut (ZMod 3)
local notation "C" => Subgroup.center (Detect194.Aut (ZMod 3))

/-- Count automorphisms by choosing a basis of the given product space. -/
theorem aut_size : Nat.card L = 11232 := by
  have rank : Module.finrank K (Vec K) = 3 := by
    change Module.finrank K (K × K × K) = 3
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  let basis := Module.finBasisOfFinrankEq K (Vec K) rank
  let equiv := (Matrix.GeneralLinearGroup.toLin' basis).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Vec K))
  rw [← Nat.card_congr equiv.toEquiv, Matrix.card_GL_field, ZMod.card]
  decide

/-- Identity and negation give two distinct central elements. -/
theorem center_bound : 2 ≤ Nat.card C := by
  have fin : Finite L := Nat.finite_of_card_ne_zero (by rw [aut_size]; decide)
  let _ := Fintype.ofFinite C
  let n : L := LinearEquiv.neg K
  have mem : n ∈ C := by
    apply Subgroup.mem_center_iff.mpr
    intro f
    apply LinearEquiv.ext
    intro x
    exact map_neg f x
  have ne : (⟨n,mem⟩ : C) ≠ 1 := by
    intro h
    have e := congrArg (fun f : C => (f.val (1,0,0)).1) h
    exact (by decide : (-1 : K) ≠ 1) e
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨_,_,ne⟩⟩

theorem quotient_bound : Nat.card (L ⧸ C) ≤ 5616 := by
  have le := Nat.mul_le_mul_left (Nat.card (L ⧸ C)) center_bound
  rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup,aut_size] at le
  omega

/-- The prescribed image of a fails to commute with B. -/
theorem noncentral : (A : L) ∉ C := by
  intro h
  have e := congrArg (fun f : L => (f (1,0,0)).1) (Subgroup.mem_center_iff.mp h B)
  change (b₀ (a₀ (1,0,0) : Vec K)).1 = (a₀ (b₀ (1,0,0) : Vec K)).1 at e
  simp [b₀,a₀] at e

theorem projective_detection : ∃ f : G →* (L ⧸ C), f F.a ≠ 1 := by
  have two : (2 : K) ≠ 0 := by decide
  have sol : Conic (-1 : K) (-1) := by unfold Conic; decide
  refine ⟨(QuotientGroup.mk' C).comp (rho two sol), ?_⟩
  rw [MonoidHom.comp_apply, rho_a, QuotientGroup.mk'_apply]
  exact mt (QuotientGroup.eq_one_iff (N:=C) _).mp noncentral

/-- The image gives a genuine quotient. No generation of the entire
projective group is needed for the bound. -/
theorem upper :
    ∃ (H : Type) (_ : Group H), Finite H ∧ Nat.card H ≤ 5616 ∧
      ∃ f : G →* H, Function.Surjective f ∧ f F.a ≠ 1 := by
  have fin : Finite L := Nat.finite_of_card_ne_zero (by rw [aut_size]; decide)
  obtain ⟨f,h⟩ := projective_detection
  refine ⟨f.range, inferInstance, inferInstance, ?_, f.rangeRestrict, f.rangeRestrict_surjective, ?_⟩
  · exact (Nat.card_le_card_of_injective f.range.subtype Subtype.val_injective).trans quotient_bound
  · exact fun he => h (congrArg Subtype.val he)

#print axioms aut_size
#print axioms center_bound
#print axioms quotient_bound
#print axioms noncentral
#print axioms projective_detection
#print axioms upper

end WallFinite.Upper
