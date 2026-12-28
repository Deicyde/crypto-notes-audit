import Blocks
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/- Repeated blocks are counted at their indices. The points counted for
   extensions of an observed subset always lie outside the erased set Z. -/
namespace Audit206
open Finset

variable {k n q d Q : ℕ} {Z : Finset (Fin n)} {B : Fin (d+1) → Finset (Fin n)}

def incident (B : Fin (d+1) → Finset (Fin n)) (T : Finset (Fin n)) : Finset (Fin (d+1)) :=
  univ.filter fun i => T ⊆ B i

/-- Count pairs consisting of a new surviving position and a block through
    the extended set. A block through T can add at most k−1−|T| positions. -/
theorem extension_count (hb : BlockCover k q Z B) (T : Finset (Fin n))
    (clean : Disjoint T Z) {L : ℕ}
    (many : ∀ v ∉ Z, v ∉ T → L ≤ (incident B (insert v T)).card) :
    (n - Z.card - T.card) * L ≤ (incident B T).card * (k - 1 - T.card) := by
  let A := univ \ Z
  have sub : T ⊆ A := fun v hv => mem_sdiff.mpr ⟨mem_univ v, disjoint_left.mp clean hv⟩
  have num : (A \ T).card = n - Z.card - T.card := by
    rw [card_sdiff_of_subset sub]
    unfold A
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  rw [← num]
  refine card_mul_le_card_mul (fun v i => v ∈ B i) ?_ ?_
  · intro v hv
    obtain ⟨hvA, out⟩ := mem_sdiff.mp hv
    refine (many v (mem_sdiff.mp hvA).2 out).trans (card_le_card ?_)
    intro i hi
    obtain ⟨mem, rest⟩ := insert_subset_iff.mp (mem_filter.mp hi).2
    exact (mem_bipartiteAbove _).mpr ⟨mem_filter.mpr ⟨mem_univ _, rest⟩, mem⟩
  · intro i hi
    have inside : T ⊆ B i := (mem_filter.mp hi).2
    have keep : (A \ T).bipartiteBelow (fun v i => v ∈ B i) i ⊆ B i \ T := by
      intro v hv
      obtain ⟨fresh, mem⟩ := (mem_bipartiteBelow _).mp hv
      exact mem_sdiff.mpr ⟨mem, (mem_sdiff.mp fresh).2⟩
    refine (card_le_card keep).trans ?_
    rw [card_sdiff_of_subset inside]
    have := hb.1 i
    omega

private theorem strict_step {M r L c : ℕ} (hQ : 2 ≤ Q) (hr : 0 < r)
    (le : r ≤ M) (pos : 0 < L) (h : (Q * M - r) * L ≤ c * (M - r)) :
    Q * L + 1 ≤ c := by
  have gap : Q * (M - r) < Q * M - r := by
    rw [Nat.mul_sub_left_distrib]
    have extra := Nat.mul_le_mul_right r hQ
    have enough := Nat.mul_le_mul_left Q le
    omega
  apply Nat.succ_le_iff.mpr
  apply Nat.lt_of_mul_lt_mul_right (a := M - r)
  rw [Nat.mul_right_comm Q L]
  exact (Nat.mul_lt_mul_of_pos_right gap pos).trans_le h

/-- Descend from the q-sets. For a nonempty r-set at distance t = q−r,
    the lower bound on its incidence is 1 + Q + ... + Q^t. -/
theorem nonempty_incidence (hb : BlockCover k q Z B) (size : n - Z.card = Q * (k - 1))
    (hQ : 2 ≤ Q) (lt : q < k) (t : ℕ) (T : Finset (Fin n)) (clean : Disjoint T Z)
    (pos : 0 < T.card) (depth : T.card + t = q) :
    (∑ i ∈ range (t + 1), Q ^ i) ≤ (incident B T).card := by
  induction t generalizing T with
  | zero =>
    obtain ⟨i, hi⟩ := hb.2 T clean (by omega)
    have mem : i ∈ incident B T := mem_filter.mpr ⟨mem_univ _, hi⟩
    simpa using (show 1 ≤ (incident B T).card from card_pos.mpr ⟨i, mem⟩)
  | succ t ih =>
    rw [sum_range_succ', pow_zero]
    simp only [pow_succ', ← mul_sum]
    refine strict_step (M := k - 1) hQ pos (by omega) ?_ ?_
    · exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr (Nat.succ_pos _), by simp⟩
    rw [← size]
    refine extension_count hb T clean ?_
    intro v hv fresh
    refine ih (insert v T) (disjoint_insert_left.mpr ⟨hv, clean⟩) ?_ ?_ <;>
      rw [card_insert_of_notMem fresh] <;> omega

/-- For exactly Q(k−1) surviving positions, the final step through the
    empty set contributes a factor Q with no rounding increment. -/
theorem incidence_bound (hb : BlockCover k q Z B) (size : n - Z.card = Q * (k - 1))
    (hQ : 2 ≤ Q) (pos : 1 ≤ q) (lt : q < k) :
    Q * (∑ i ∈ range q, Q ^ i) ≤ d + 1 := by
  have count := extension_count (L := ∑ i ∈ range q, Q ^ i) hb ∅ (by simp) (by
    intro v hv _
    have h := nonempty_incidence hb size hQ lt (q - 1) {v} (by simpa using hv)
      (by simp) (by rw [card_singleton]; omega)
    rwa [Nat.sub_add_cancel pos] at h)
  have all : (incident B ∅).card = d + 1 := by simp [incident]
  rw [all, card_empty, Nat.sub_zero, Nat.sub_zero, size, Nat.mul_right_comm Q] at count
  exact Nat.le_of_mul_le_mul_right count (by omega)

#print axioms extension_count
#print axioms nonempty_incidence
#print axioms incidence_bound
end Audit206
