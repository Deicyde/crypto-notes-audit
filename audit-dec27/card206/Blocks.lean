import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

/- A covering design on the surviving evaluation positions. Requiring
   coverage of every size up to q also handles too few survivors. -/
namespace Audit206
open Finset
variable {k n q d : ℕ} {Z : Finset (Fin n)} {B : Fin (d+1) → Finset (Fin n)}

def BlockCover (k q : ℕ) (Z : Finset (Fin n)) (B : Fin (d+1) → Finset (Fin n)) : Prop :=
  (∀ i, (B i).card < k) ∧
  ∀ σ : Finset (Fin n), Disjoint σ Z → σ.card ≤ q → ∃ i, σ ⊆ B i

theorem size_needed (hb : BlockCover k q Z B) (pos : 0 < q) :
    n ≤ Z.card + (d+1) * (k-1) := by
  have sub : univ ⊆ Z ∪ univ.biUnion B := by
    intro v _
    by_cases hv : v ∈ Z
    · exact mem_union_left _ hv
    obtain ⟨i,h⟩ := hb.2 {v} (by simpa) (by rw [card_singleton]; omega)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h (mem_singleton_self _)⟩)
  have bound := card_biUnion_le_card_mul univ B (k-1) fun i _ => by
    have := hb.1 i
    omega
  simpa using (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left bound _))

theorem enough_blocks (hb : BlockCover k q Z B) (room : Z.card + k ≤ n) : q ≤ d := by
  have missing (i) : ∃ v, v ∉ Z ∧ v ∉ B i := by
    by_contra! no
    have sub : univ ⊆ Z ∪ B i := by
      intro v _
      exact mem_union.mpr (or_iff_not_imp_left.mpr (no v))
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_univ,Fintype.card_fin] at h
    have := hb.1 i
    omega
  choose v clean miss using missing
  by_contra! lt
  have cap : (univ.image v).card ≤ q := card_image_le.trans (by rw [card_univ,Fintype.card_fin];omega)
  have out : Disjoint (univ.image v) Z := by
    rw [disjoint_left]
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact clean i
  obtain ⟨i,hi⟩ := hb.2 _ out cap
  exact miss i (hi (mem_image_of_mem v (mem_univ i)))

theorem omit_one (room : Z.card + k = n) (lt : q < k) :
    ∃ B : Fin (q+1) → Finset (Fin n), BlockCover k q Z B := by
  let U := univ \ Z
  have card : U.card = k := by
    simp only [U,card_sdiff_of_subset (subset_univ Z),card_univ,Fintype.card_fin]
    omega
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (s := U) (show q+1 ≤ U.card by omega)
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans sz)).symm
  have inside (i : Fin (q+1)) : (e i).val ∈ U := sub (e i).property
  refine ⟨fun i => U.erase (e i).val,fun i => ?_,fun σ hσ cap => ?_⟩
  · exact (card_erase_lt_of_mem (inside i)).trans_eq card
  have someout : ¬ T ⊆ σ := fun h => by have := (card_le_card h).trans cap; omega
  obtain ⟨v,hv,out⟩ := not_subset.mp someout
  obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
  refine ⟨i,fun a ha => ?_⟩
  change a ∈ U.erase (e i).val
  rw [hi]
  exact mem_erase.mpr ⟨fun eq => out ((show a = v from eq) ▸ ha),mem_sdiff.mpr ⟨mem_univ a,disjoint_left.mp hσ ha⟩⟩

#print axioms size_needed
#print axioms enough_blocks
#print axioms omit_one
end Audit206
