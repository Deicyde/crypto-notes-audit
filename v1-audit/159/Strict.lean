import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option maxHeartbeats 1400000
namespace StrictRank
abbrev K := ZMod 2
variable {V I : Type} [AddCommGroup V] [Module K V]

private theorem bit (a : K) : a = 0 ∨ a = 1 := by
  exact (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a

private theorem separate {W : Submodule K V} {t : V} (ht : t ∉ W) :
    ∃ l : V →ₗ[K] K, l t = 1 ∧ ∀ v ∈ W, l v = 0 := by
  obtain ⟨l,h,hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  refine ⟨l,(bit _).resolve_left h, fun v hv => ?_⟩
  have hh : l v ∈ W.map l := ⟨v,hv,rfl⟩
  rwa [hl, Submodule.mem_bot] at hh

/-- With no target in any pair span, the column indexed by each easy point
provides a zero missed by a pairing of every nonzero diagonal with a zero. -/
theorem strict [Finite V] [Finite I] (x : I → V) (t : V)
    (outside : ∀ i j : I, t ∉ Submodule.span K ({x i, x j} : Set V)) :
    ∃ (J : Type) (_ : Fintype J) (M : V →ₗ[K] Matrix J J K),
      ∀ i, 2 * (M (x i)).rank < (M t).rank := by
  classical
  have : Finite (V →ₗ[K] K) := Finite.of_injective
    (fun l : V →ₗ[K] K => (l : V → K)) (fun _ _ h => LinearMap.ext (congrFun h))
  let J := {z : I × (V →ₗ[K] K) // z.2 t = 1 ∧ z.2 (x z.1) = 0}
  let _ := Fintype.ofFinite J
  let L : J → V →ₗ[K] K := fun z => z.val.2
  let M : V →ₗ[K] Matrix J J K := (Matrix.diagonalLinearMap J K K).comp (LinearMap.pi L)
  have rank (u : V) : (M u).rank = Fintype.card {z : J // L z u ≠ 0} :=
    Matrix.rank_diagonal (fun z => L z u)
  refine ⟨J, inferInstance, M, fun i => ?_⟩
  have full : (M t).rank = Fintype.card J := by
    rw [rank]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun z => by simp [L,z.property.1]))
  have shift (j : I) : ∃ w : V →ₗ[K] K, w t = 0 ∧ w (x j) = 0 ∧
      ∀ z : J, z.val.1 = j → L z (x i) ≠ 0 → w (x i) = 1 := by
    by_cases h : x i ∈ Submodule.span K ({t,x j} : Set V)
    · refine ⟨0,rfl,rfl,fun z hz hn => ?_⟩
      obtain ⟨a,b,eq⟩ := Submodule.mem_span_pair.mp h
      rcases bit a with rfl | rfl
      · have hh : L z (x j) = 0 := by rw [← hz]; exact z.property.2
        exact (hn (by rw [← eq,zero_smul,zero_add,map_smul,hh,smul_zero])).elim
      · rw [one_smul] at eq
        exact (outside i j (Submodule.mem_span_pair.mpr
          ⟨1,-b,by rw [one_smul,neg_smul,←eq,add_neg_cancel_right]⟩)).elim
    obtain ⟨w,hw,zero⟩ := separate h
    exact ⟨w,zero _ (Submodule.subset_span (by simp)),zero _ (Submodule.subset_span (by simp)),
      fun _ _ _ => hw⟩
  choose w ht hx one using shift
  let flip (z : J) : J := ⟨(z.val.1, L z + w z.val.1),
    by simp [LinearMap.add_apply,ht,hx,L,z.property.1,z.property.2]⟩
  have inj : Function.Injective flip := by
    rintro ⟨⟨j,l⟩,h⟩ ⟨⟨k,m⟩,h'⟩ hh
    have pair : (j,l+w j) = (k,m+w k) := congrArg Subtype.val hh
    obtain rfl : j = k := congrArg Prod.fst pair
    have e : l = m := add_right_cancel (congrArg Prod.snd pair : l+w j = m+w j)
    subst m
    rfl
  let P (z : J) := L z (x i) ≠ 0
  let send (z : {z : J // P z}) : {z : J // ¬P z} :=
    ⟨flip z.val,fun h => h (by
      change L z.val (x i) + w z.val.val.1 (x i) = 0
      rw [(bit _).resolve_left z.property,one _ _ rfl z.property]
      decide)⟩
  obtain ⟨l,hl,zero⟩ := separate (outside i i)
  let miss : J := ⟨(i,l),hl,zero _ (Submodule.subset_span (by simp))⟩
  have empty : ¬P miss := fun h => h miss.property.2
  have hlt := Fintype.card_lt_of_injective_of_notMem send
    (fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)))
    (b := ⟨miss,empty⟩) (by
      rintro ⟨z,h⟩
      have hi : z.val.val.1 = i := congrArg (fun y => y.val.val.1) h
      exact z.property (by rw [← hi]; exact z.val.property.2))
  rw [Fintype.card_subtype_compl P] at hlt
  rw [rank,full]
  change 2 * Fintype.card {z : J // P z} < Fintype.card J
  omega

#print axioms strict
end StrictRank
