import Affine
import Incidence

noncomputable section
namespace Audit206.Affine
open Finset
open scoped Classical

private theorem series (Q : ℕ) (hQ : 2 ≤ Q) (q : ℕ) :
    (Q-1) * (∑ i ∈ range q, Q^i) = Q^q - 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ,Nat.mul_add,ih,Nat.sub_mul,one_mul,pow_succ']
    have lo : 0 < Q^q := Nat.pow_pos (by omega)
    have le := Nat.mul_le_mul_right (Q^q) hQ
    omega

theorem optimal (F : Type) [Field F] [Fintype F] {q n b k : ℕ} (Z : Finset (Fin n))
    (pos : 0 < q) (lt : q < k) (size : n-Z.card = Fintype.card F ^ q * b)
    (dim : k = Fintype.card F ^ (q-1) * b + 1) :
    ∃ (d : ℕ) (B : Fin (d+1) → Finset (Fin n)), BlockCover k q Z B ∧
      d+1 = Fintype.card F * (∑ i ∈ range q, Fintype.card F ^ i) := by
  let Q := Fintype.card F
  have hQ : 2 ≤ Q := Fintype.one_lt_card
  have eq : Q ^ q * b = Q * (k-1) := by
    rw [dim,Nat.add_sub_cancel,← mul_assoc,← pow_succ',Nat.sub_add_cancel pos]
  let U := univ \ Z
  have card : Fintype.card ↥U = Fintype.card ((Fin q → F) × Fin b) := by
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ Z),card_univ,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact size
  let e := Fintype.equivOfCardEq card
  have bp : 0 < b := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,mul_zero] at dim
    omega
  let L (i : Fin n) := if h : i ∈ U then e ⟨i,h⟩ else (0,⟨0,bp⟩)
  have inj : Set.InjOn L ↑U := by
    intro i hi j hj same
    change i ∈ U at hi
    change j ∈ U at hj
    simp only [L,dite_eq_left hi,dite_eq_left hj] at same
    exact congrArg Subtype.val (e.injective same)
  let W := (forms F q).image (block U L)
  have nonempty : W.Nonempty := by
    obtain ⟨p,hp,_⟩ := through L pos (empty_subset U) (by simp)
    exact ⟨_,mem_image_of_mem (block U L) hp⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr nonempty).ne'
  let w := (Fintype.equivFinOfCardEq ((Fintype.card_coe W).trans hd)).symm
  let B (i) := (w i).val
  have cover : BlockCover k q Z B := by
    constructor
    · intro i
      obtain ⟨p,hp,he⟩ := mem_image.mp (w i).property
      have bound := capacity U L inj hp
      rw [he,eq] at bound
      have res := Nat.le_of_mul_le_mul_left bound (show 0 < Q by omega)
      exact lt_of_le_of_lt res (Nat.sub_lt (by omega) (by omega))
    · intro σ clean few
      have sub : σ ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp clean hi⟩
      obtain ⟨p,hp,h⟩ := through L pos sub few
      obtain ⟨i,hi⟩ := w.surjective ⟨_,mem_image_of_mem (block U L) hp⟩
      exact ⟨i,by simpa only [B,hi] using h⟩
  refine ⟨d,B,cover,le_antisymm ?_ (incidence_bound cover (size.trans eq) hQ pos lt)⟩
  have bound : (Q-1) * W.card ≤ (Q^q-1)*Q := multiplicity U L
  rw [hd,← series Q hQ, Nat.mul_assoc, Nat.mul_comm _ Q] at bound
  exact Nat.le_of_mul_le_mul_left bound (by omega)

#print axioms optimal
end Audit206.Affine
