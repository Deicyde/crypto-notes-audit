import Std

/-!
A maximal chain in each of two coordinate classes gives a rectangular grid.
In row i, p i and q i count the initial zero entries of the two gates.
This file starts from the necessary inequalities in the accompanying proof.
-/
namespace Grid147

structure Grid (k b : Nat) (p q : Nat → Nat) : Prop where
  big : 2 ≤ k
  smaller : 2*b < 3*k
  inside : ∀ i, i ≤ b → p i ≤ 3*k-b ∧ q i ≤ 3*k-b
  middle : ∀ i, i ≤ b → p i - q i ≤ k ∧ q i - p i ≤ k
  zeros : ∀ i j, i ≤ j → j ≤ b → min (p j) (q i) ≤ k - (j-i)
  ones : ∀ i j, i ≤ j → j ≤ b → 3*k-b - max (p i) (q j) ≤ k - (j-i)

variable {k b : Nat} {p q : Nat → Nat}

theorem row (h : Grid k b p q) (i : Nat) (hi : i ≤ b) :
    k-b ≤ p i ∧ k-b ≤ q i ∧ p i ≤ 2*k ∧ q i ≤ 2*k := by
  have hm := h.middle i hi
  have hz := h.zeros i i (Nat.le_refl i) hi
  have ho := h.ones i i (Nat.le_refl i) hi
  omega

theorem aligned (h : Grid k 0 p q) :
    (p 0 = k ∧ q 0 = 2*k) ∨ (p 0 = 2*k ∧ q 0 = k) := by
  have hm := h.middle 0 (by omega)
  have hz := h.zeros 0 0 (by omega) (by omega)
  have ho := h.ones 0 0 (by omega) (by omega)
  omega

/-- The extreme cuts must belong to one gate. -/
theorem ends (h : Grid k b p q) (pos : 0 < b) :
    (p 0 = 3*k-b-(k-b) ∧ p b = k-b) ∨
    (q 0 = k-b ∧ q b = 3*k-b-(k-b)) := by
  have large := h.big
  have size := h.smaller
  have inside₀ := h.inside 0 (Nat.zero_le _)
  have inside₁ := h.inside b (Nat.le_refl _)
  have row₀ := row h 0 (Nat.zero_le _)
  have row₁ := row h b (Nat.le_refl _)
  have mid₀ := h.middle 0 (Nat.zero_le _)
  have mid₁ := h.middle b (Nat.le_refl _)
  have hz := h.zeros 0 b (Nat.zero_le _) (Nat.le_refl _)
  have ho := h.ones 0 b (Nat.zero_le _) (Nat.le_refl _)
  have spread : k < 3*k-b-(k-b)-(k-b) := by omega
  have low : p b = k-b ∨ q 0 = k-b := by omega
  have high : p 0 = 3*k-b-(k-b) ∨ q b = 3*k-b-(k-b) := by omega
  rcases low with low|low <;> rcases high with high|high <;> omega

private theorem crossed {A r k u v x y z : Nat}
    (gap : u+v < A) (small : u+r+k < A) (small' : v+r+k < A)
    (atLeft : A-r ≤ y+k) (atRight : z ≤ r+k)
    (lo : min x y ≤ u) (hi : A - max x z ≤ v) : False := by
  omega

theorem at_most_one (h : Grid k b p q) : b ≤ 1 := by
  apply Nat.le_of_not_lt
  intro many
  have large := h.big
  have size := h.smaller
  let i := b/2
  have hi : 0 < i ∧ i < b ∧ i < k ∧ b-k < i := by unfold i; omega
  have ib := Nat.le_of_lt hi.2.1
  have gap : k-(i-0) + (k-(b-i)) < 3*k-b := by omega
  have small : k-(i-0)+(k-b)+k < 3*k-b := by omega
  have small' : k-(b-i)+(k-b)+k < 3*k-b := by omega
  have m₀ := h.middle 0 (Nat.zero_le _)
  have m₁ := h.middle b (Nat.le_refl _)
  rcases ends h (by omega) with hp|hq
  · exact crossed gap small small' (y := q 0) (z := q b) (x := p i)
      (by omega) (by omega) (h.zeros 0 i (Nat.zero_le _) ib)
      (h.ones i b ib (Nat.le_refl _))
  · rw [Nat.add_comm] at gap
    apply crossed gap small' small (y := p b) (z := p 0) (x := q i)
        (by omega) (by omega)
    · rw [Nat.min_comm]
      exact h.zeros i b ib (Nat.le_refl _)
    · rw [Nat.max_comm]
      exact h.ones 0 i (Nat.zero_le _) ib

theorem exchanged (h : Grid k 1 p q) :
    (p 0 = 2*k ∧ p 1 = k-1 ∧ q 0 = k ∧ q 1 = 2*k-1) ∨
    (p 0 = 2*k-1 ∧ p 1 = k ∧ q 0 = k-1 ∧ q 1 = 2*k) := by
  have large := h.big
  have m₀ := h.middle 0 (by decide)
  have m₁ := h.middle 1 (by decide)
  have z₀ := h.zeros 0 0 (by decide) (by decide)
  have o₁ := h.ones 1 1 (by decide) (by decide)
  have z₁ := h.zeros 1 1 (by decide) (by decide)
  have o₀ := h.ones 0 0 (by decide) (by decide)
  rcases ends h (by decide) with hp|hq <;> omega

end Grid147

#print axioms Grid147.row
#print axioms Grid147.aligned
#print axioms Grid147.ends
#print axioms Grid147.at_most_one
#print axioms Grid147.exchanged
