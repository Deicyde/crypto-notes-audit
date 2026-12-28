import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Powerset

/-! Descent of a nontrivial central element of the vertex group to a
nonabelian simple section. The maximal normal subgroup used below need
only be normal in the normal closure, not in the ambient group. -/

namespace WallAudit.Descent
open Subgroup
universe w

theorem simple_factor (A : Type w) [Group A] [Finite A] [Nontrivial A] :
    ∃ (L : Subgroup A) (_ : L.Normal), L ≠ ⊤ ∧ IsSimpleGroup (A ⧸ L) := by
  let : Finite (Subgroup A) :=
    Finite.of_injective (fun K : Subgroup A => (K : Set A)) SetLike.coe_injective
  let s : Set (Subgroup A) := {L | L.Normal ∧ L ≠ ⊤}
  have ne : s.Nonempty := ⟨⊥, inferInstanceAs (⊥ : Subgroup A).Normal, bot_ne_top⟩
  obtain ⟨L, ⟨nL, proper⟩, h⟩ := s.toFinite.exists_maximal ne
  let : L.Normal := nL
  let : Nontrivial (A ⧸ L) := QuotientGroup.nontrivial_iff.mpr proper
  refine ⟨L, nL, proper, ⟨?_⟩⟩
  intro R nR
  let π := QuotientGroup.mk' L
  have inj := Subgroup.comap_injective (QuotientGroup.mk'_surjective L)
  by_cases ht : R.comap π = ⊤
  · exact Or.inr (inj (ht.trans (Subgroup.comap_top π).symm))
  left
  apply inj
  rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
  have hl := QuotientGroup.le_comap_mk' L R
  exact le_antisymm (h (y := R.comap π) ⟨inferInstanceAs (R.comap π).Normal, ht⟩ hl) hl

variable {H : Type w} [Group H]

theorem surviving_conjugate {z : H} (K : Subgroup H) [K.Normal]
    (gen : K = normalClosure {z}) (Z : K) (hZ : (Z : H) = z)
    (L : Subgroup K) (proper : L ≠ ⊤) :
    ∃ g : H, MulAut.conjNormal g Z ∉ L := by
  by_contra! all
  have lead : K ≤ L.map K.subtype := by
    have gen' : closure (Group.conjugatesOfSet {z}) ≤ L.map K.subtype := by
      apply (Subgroup.closure_le _).mpr
      intro x hx
      obtain ⟨y, hy, hyx⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain rfl := Set.mem_singleton_iff.mp hy
      obtain ⟨g, rfl⟩ := isConj_iff.mp hyx
      exact mem_map.mpr ⟨_, all g, by
        change (↑(MulAut.conjNormal g Z) : H) = _
        rw [MulAut.conjNormal_apply, hZ]⟩
    exact (le_of_eq gen).trans gen'
  apply proper
  apply Subgroup.map_injective K.subtype_injective
  rw [Subgroup.map_top, range_subtype]
  exact le_antisymm (Subgroup.map_subtype_le L) lead

theorem simple [Finite H] {u v z : H}
    (hu : u ∈ normalClosure {z}) (hv : v ∈ normalClosure {z})
    (u3 : u^3 = 1) (v3 : v^3 = 1) (hz : z = (u*v)^3) (nz : z ≠ 1)
    (cu : Commute z u) (cv : Commute z v) (z2 : z^2 = 1) (braid : u*v*u = v*u*v) :
    ∃ (S : Type w) (_ : Group S), Finite S ∧ IsSimpleGroup S ∧ Nat.card S ≤ Nat.card H ∧
      ∃ U V : S, ¬ Commute U V ∧ U^3 = 1 ∧ V^3 = 1 ∧ (U*V)^3 ≠ 1 ∧
        Commute ((U*V)^3) U ∧ Commute ((U*V)^3) V ∧ ((U*V)^3)^2 = 1 ∧ U*V*U = V*U*V := by
  let K : Subgroup H := normalClosure {z}
  let x : K := ⟨u, hu⟩
  let y : K := ⟨v, hv⟩
  let w : K := ⟨z, subset_normalClosure (Set.mem_singleton _)⟩
  let : Nontrivial K := ⟨w, 1, fun h => nz (congrArg K.subtype h)⟩
  obtain ⟨L, nL, proper, simpL⟩ := simple_factor K
  obtain ⟨g, alive⟩ := surviving_conjugate K rfl w rfl L proper
  let f := (QuotientGroup.mk' L).comp
    (MulAut.conjNormal (H := K) g).toMonoidHom
  have nonzero : f w ≠ 1 := fun h => alive ((QuotientGroup.eq_one_iff _).mp h)
  have xx : x^3 = 1 := Subtype.ext u3
  have yy : y^3 = 1 := Subtype.ext v3
  have zz : w = (x*y)^3 := Subtype.ext hz
  have cx : w*x = x*w := Subtype.ext cu.eq
  have cy : w*y = y*w := Subtype.ext cv.eq
  have ww : w^2 = 1 := Subtype.ext z2
  have br : x*y*x = y*x*y := Subtype.ext braid
  have hU : f x ^ 3 = 1 := by rw [← map_pow, xx, map_one]
  have hV : f y ^ 3 = 1 := by rw [← map_pow, yy, map_one]
  have hZ : (f x * f y)^3 = f w := by rw [← map_mul, ← map_pow, ← zz]
  have noncomm : ¬ Commute (f x) (f y) := by
    intro c
    apply nonzero
    rw [← hZ, c.mul_pow, hU, hV, one_mul]
  have bound := Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective L)
  refine ⟨K ⧸ L, inferInstance, inferInstance, simpL,
    bound.trans (Nat.card_le_card_of_injective _ K.subtype_injective), f x, f y,
    noncomm, hU, hV, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hZ]
    exact nonzero
  · rw [hZ]
    exact show f w * f x = f x * f w by rw [← map_mul, cx, map_mul]
  · rw [hZ]
    exact show f w * f y = f y * f w by rw [← map_mul, cy, map_mul]
  · rw [hZ, ← map_pow, ww, map_one]
  · simpa only [map_mul] using congrArg f br

#print axioms simple_factor
#print axioms surviving_conjugate
#print axioms simple
end WallAudit.Descent
