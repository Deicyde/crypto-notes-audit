import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/- A lower bound on total Hamming distance, valid for any list and center.
   I is the set of active positions, R i the words matching there.
   Outside I at least P times the number of outliers must disagree.
   Ordered pairs keep all the counts integral. -/
open Finset
namespace ListDistance
variable {α ι : Type*} [DecidableEq α]

private theorem incidence (S : Finset α) (I : Finset ι) (R : ι → Finset α)
    (sub : ∀ i ∈ I, R i ⊆ S) :
    ∑ i ∈ I, #(R i).offDiag = ∑ p ∈ S.offDiag, #{i ∈ I | p ∈ (R i).offDiag} := by
  calc
    _ = ∑ i ∈ I, ∑ p ∈ S.offDiag, if p ∈ (R i).offDiag then 1 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have h : S.offDiag.filter (· ∈ (R i).offDiag) = (R i).offDiag := by
        ext p
        exact mem_filter.trans (and_iff_right_of_imp fun hp => offDiag_mono (sub i hi) hp)
      simp only [sum_boole, h, Nat.cast_id]
    _ = _ := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]

/-- Every pair matches in at most c positions, with e extra allowed
    for pairs incident to the outlier set B. Use (c,e) = (1,1) or (0,2). -/
theorem distance (S B : Finset α) (I : Finset ι) (R : ι → Finset α) (P c e : ℕ)
    (sub : ∀ i ∈ I, R i ⊆ S) (room : #S * e ≤ P)
    (pair : ∀ p ∈ S.offDiag, #{i ∈ I | p ∈ (R i).offDiag} ≤
      c + (if p ∈ (B ×ˢ S) ∪ (S ×ˢ B) then 1 else 0) * e) :
    2 * #I * #S ≤ 2 * ((∑ i ∈ I, (#S - #(R i))) + P * #B) + #S.offDiag * c + 2 * #I := by
  let U := (B ×ˢ S) ∪ (S ×ˢ B)
  have hp : ∑ i ∈ I, #(R i).offDiag ≤ #S.offDiag * c + 2 * (P * #B) := by
    rw [incidence S I R sub]
    calc
      _ ≤ ∑ p ∈ S.offDiag, (c + (if p ∈ U then 1 else 0) * e) := sum_le_sum pair
      _ = #S.offDiag * c + #(S.offDiag.filter (· ∈ U)) * e := by
        simp only [sum_add_distrib, sum_const, ← sum_mul, sum_boole, Nat.cast_id, nsmul_eq_mul]
      _ ≤ #S.offDiag * c + #U * e := Nat.add_le_add_left
        (Nat.mul_le_mul_right e (card_le_card fun _ hp => (mem_filter.mp hp).2)) _
      _ ≤ _ := by
        have hu : #U ≤ #B * #S + #S * #B := by
          simpa only [card_product] using card_union_le (B ×ˢ S) (S ×ˢ B)
        have h₁ := Nat.mul_le_mul_right #B room
        have h₂ := Nat.mul_le_mul_right e hu
        nlinarith only [h₁, h₂]
  have localBound (i) (hi : i ∈ I) :
      2 * #S ≤ 2 * (#S - #(R i)) + #(R i).offDiag + 2 := by
    have := card_le_card (sub i hi)
    rw [offDiag_card]
    by_cases h : #(R i) ≤ 1
    · omega
    have aux := Nat.mul_le_mul_right (#(R i) - 1) (show 2 ≤ #(R i) by omega)
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at aux
    omega
  have hd := sum_le_sum localBound
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hd
  nlinarith only [hd, hp]
variable {F : Type*} [Field F] [DecidableEq F]

def symbol (s : F) (u : F × F × F) := u.2.1 - s*u.1 + s^2*u.2.2

private theorem match_bound (u v : F × F × F) (hne : u ≠ v) (T : Finset F)
    (eqn : ∀ s ∈ T, symbol s u = symbol s v) :
    #T ≤ 2 ∧ (u.2.2 = v.2.2 → #T ≤ 1) ∧ (u.1 = v.1 → u.2.2 = v.2.2 → #T = 0) := by
  have none (hx : u.1 = v.1) (hz : u.2.2 = v.2.2) : #T = 0 := by
    by_contra hn
    obtain ⟨s, hs⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    have h := eqn s hs
    unfold symbol at h
    rw [hx, hz] at h
    exact hne (Prod.ext hx (Prod.ext (sub_left_inj.mp (add_right_cancel h)) hz))
  refine ⟨?_, ?_, none⟩
  swap
  · intro hz
    apply card_le_one_iff.mpr
    intro s t hs ht
    by_contra hst
    have aux : (s-t)*(u.1-v.1) = 0 := by
      calc
        _ = symbol t u - symbol t v - (symbol s u - symbol s v) := by
          unfold symbol
          rw [hz]
          ring
        _ = 0 := by rw [eqn s hs, eqn t ht, sub_self, sub_self, sub_self]
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp aux).resolve_left (sub_ne_zero.mpr hst))
    exact (Nat.ne_of_gt (card_pos.mpr ⟨s,hs⟩)) (none hx hz)
  by_cases few : #T ≤ 1
  · omega
  obtain ⟨s,hs,t,ht,hst⟩ := one_lt_card.mp (by omega : 1 < #T)
  have line (r) (hr : r ∈ T) (hne' : s ≠ r) :
      (s+r)*(u.2.2-v.2.2) = u.1-v.1 := by
    have zz : (s-r)*((s+r)*(u.2.2-v.2.2) - (u.1-v.1)) = 0 := by
      calc
        _ = symbol s u - symbol s v - (symbol r u - symbol r v) := by unfold symbol; ring
        _ = 0 := by rw [eqn s hs, eqn r hr, sub_self, sub_self, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_left (sub_ne_zero.mpr hne'))
  have hz : u.2.2 ≠ v.2.2 := by
    intro hz
    have hx := line t ht hst
    rw [hz, sub_self, mul_zero] at hx
    exact few (by rw [none (sub_eq_zero.mp hx.symm) hz]; decide)
  have sub : T ⊆ ({s,t} : Finset F) := by
    intro r hr
    simp only [mem_insert, mem_singleton]
    by_cases h : s = r
    · exact Or.inl h.symm
    exact Or.inr (add_left_cancel (mul_right_cancel₀ (sub_ne_zero.mpr hz)
      ((line r hr h).trans (line t ht hst).symm)))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by rw [card_singleton]))

def hits (S : Finset (F × F × F)) (y : F → F) (i : F) :=
  S.filter fun u => symbol i u = y i

/-- With equal z on the main class use both = false. With equal x and z
    use both = true. The center y on the active slopes is arbitrary. -/
theorem profile (S B : Finset (F × F × F)) (I : Finset F) (y : F → F)
    (P : ℕ) (both : Bool)
    (common : ∀ u ∈ S, u ∉ B → ∀ v ∈ S, v ∉ B →
      u.2.2 = v.2.2 ∧ (both = true → u.1 = v.1))
    (room : #S * (if both then 2 else 1) ≤ P) :
    2 * #I * #S ≤ 2 * ((∑ i ∈ I, (#S - #(hits S y i))) + P * #B)
      + #S.offDiag * (if both then 0 else 1) + 2 * #I := by
  refine distance S B I _ P _ _ (fun i _ => filter_subset _ _) room ?_
  intro p hp
  obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp hp
  have h := match_bound p.1 p.2 hne (I.filter fun i => p ∈ (hits S y i).offDiag) (by
    intro i hi
    obtain ⟨a,b,_⟩ := mem_offDiag.mp (mem_filter.mp hi).2
    exact (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  by_cases flag : p ∈ (B ×ˢ S) ∪ (S ×ˢ B)
  · rw [ite_eq_left flag]
    cases both <;> exact h.1
  rw [ite_eq_right flag]
  have c := common _ hu (fun a => flag (mem_union_left _ (mem_product.mpr ⟨a,hv⟩)))
    _ hv (fun b => flag (mem_union_right _ (mem_product.mpr ⟨hu,b⟩)))
  cases both
  · exact h.2.1 c.1
  · exact (h.2.2 (c.2 rfl) c.1).le

#print axioms profile
end ListDistance
