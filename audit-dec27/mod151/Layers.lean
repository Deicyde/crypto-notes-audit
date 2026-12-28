import Majority.Background.FormulaSize
import Majority.Statements.Formulas

/- The native jump compares Boolean layers k-1 and k+1.
   Every use of this comparison below is at an interior centre. -/
namespace Audit151
open Majority Finset

/-- Every weight in range is realized by an actual Boolean input. -/
theorem layer_point {n m : ℕ} (hm : m ≤ n) : ∃ x : Fin n → Bool, ones x = m := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := m) (by simpa using hm)
  refine ⟨fun i => decide (i ∈ s), ?_⟩
  rw [ones_eq_card]
  simpa using hs

theorem jump_iff {n q k : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k) (hlt : k < n) :
    JumpsAt (divisible n q) k ↔ q ∣ (k - 1) ∨ q ∣ (k + 1) := by
  constructor
  · intro jump
    obtain ⟨x, hx⟩ := layer_point (n := n) (m := k - 1) (by omega)
    obtain ⟨y, hy⟩ := layer_point (n := n) (m := k + 1) (by omega)
    have diff := jump x y (by omega) hy
    by_contra! both
    exact diff (by simp [divisible, hx, hy, both.1, both.2])
  · intro jump x y hx hy
    have left : ones x = k - 1 := by omega
    have apart (a : q ∣ (k - 1)) (b : q ∣ (k + 1)) : False := by
      have two : q ∣ 2 := by
        rw [show 2 = k + 1 - (k - 1) by omega]
        exact Nat.dvd_sub b a
      have := Nat.le_of_dvd (by decide : 0 < 2) two
      omega
    rcases jump with a | b
    · have b : ¬q ∣ (k + 1) := apart a
      simp [divisible, left, hy, a, b]
    · have a : ¬q ∣ (k - 1) := fun a => apart a b
      simp [divisible, left, hy, a, b]

/-- A jump at distance at least r forces a positive multiple in the
enlarged interval. This direction does not require any width hypothesis. -/
theorem jump_multiple {n q r : ℕ} (hr : 2 ≤ r) (hq : 3 ≤ q)
    (jump : ∃ k, r ≤ k ∧ k + r ≤ n ∧ JumpsAt (divisible n q) k) :
    ∃ m, r - 1 ≤ m ∧ m + (r - 1) ≤ n ∧ q ∣ m := by
  obtain ⟨k, lo, hi, hk⟩ := jump
  rcases (jump_iff hq (by omega) (by omega)).1 hk with h | h
  · exact ⟨k - 1, by omega, by omega, h⟩
  · exact ⟨k + 1, by omega, by omega, h⟩

theorem jump_fit {n q r : ℕ} (hr : 2 ≤ r) (hq : 3 ≤ q)
    (jump : ∃ k, r ≤ k ∧ k + r ≤ n ∧ JumpsAt (divisible n q) k) :
    q + (r - 1) ≤ n := by
  obtain ⟨m, lo, hi, h⟩ := jump_multiple hr hq jump
  have := Nat.le_of_dvd (by omega : 0 < m) h
  omega

/-- Once two adjacent centres are available, the union of their two
shifted ranges is the whole enlarged interval. -/
theorem jump_multiple_iff {n q r : ℕ} (hr : 2 ≤ r) (hq : 3 ≤ q) (wide : 2 * r + 1 ≤ n) :
    (∃ k, r ≤ k ∧ k + r ≤ n ∧ JumpsAt (divisible n q) k) ↔
      ∃ m, r - 1 ≤ m ∧ m + (r - 1) ≤ n ∧ q ∣ m := by
  refine ⟨jump_multiple hr hq, ?_⟩
  rintro ⟨m, lo, hi, h⟩
  by_cases small : m ≤ r
  · refine ⟨m + 1, by omega, by omega, (jump_iff hq (by omega) (by omega)).2 (.inl ?_)⟩
    rwa [Nat.add_sub_cancel]
  · refine ⟨m - 1, by omega, by omega, (jump_iff hq (by omega) (by omega)).2 (.inr ?_)⟩
    rwa [Nat.sub_add_cancel (by omega)]

/-- The single-centre boundary keeps both residue tests. -/
theorem centre_iff {q r : ℕ} (hr : 2 ≤ r) (hq : 3 ≤ q) :
    (∃ k, r ≤ k ∧ k + r ≤ 2 * r ∧ JumpsAt (divisible (2 * r) q) k) ↔
      q ∣ (r - 1) ∨ q ∣ (r + 1) := by
  have mid := jump_iff (n := 2 * r) (k := r) hq (by omega) (by omega)
  constructor
  · rintro ⟨k, lo, hi, jump⟩
    obtain rfl : k = r := by omega
    exact mid.1 jump
  · exact fun h => ⟨r, le_rfl, by omega, mid.2 h⟩

/-- If q is too small to use directly, the next multiple above r-2 is
at most (r-2)+q, hence at most 2r-4. -/
theorem jump_sharp {n q r : ℕ} (hr : 2 ≤ r) (hq : 3 ≤ q)
    (hn : 3 * r ≤ n + 5) (wide : 2 * r + 1 ≤ n) (fit : q + (r - 1) ≤ n) :
    ∃ k, r ≤ k ∧ k + r ≤ n ∧ JumpsAt (divisible n q) k := by
  apply (jump_multiple_iff hr hq wide).2
  by_cases big : r - 1 ≤ q
  · exact ⟨q, big, fit, dvd_refl _⟩
  have rem := Nat.mod_lt (r - 2) (by omega : 0 < q)
  have eq := Nat.mod_add_div (r - 2) q
  refine ⟨q * ((r - 2) / q) + q, by omega, by omega, ?_⟩
  exact dvd_add (dvd_mul_right _ _) (dvd_refl _)

theorem jump_range {n q r : ℕ} (hr : 2 ≤ r) (hq : 3 ≤ q)
    (hn : 3 * (r - 1) ≤ n) (wide : 2 * r + 1 ≤ n) (fit : q + (r - 1) ≤ n) :
    ∃ k, r ≤ k ∧ k + r ≤ n ∧ JumpsAt (divisible n q) k :=
  jump_sharp hr hq (by omega) wide fit

theorem jump_range_iff {n q r : ℕ} (hr : 2 ≤ r) (hq : 3 ≤ q)
    (hn : 3 * (r - 1) ≤ n) (wide : 2 * r + 1 ≤ n) :
    (∃ k, r ≤ k ∧ k + r ≤ n ∧ JumpsAt (divisible n q) k) ↔ q + (r - 1) ≤ n :=
  ⟨jump_fit hr hq, jump_range hr hq hn wide⟩

/-- The threshold for all admissible moduli is exact. Below it q=r-2
fits, but its first multiple is too low and its second is too high. -/
theorem uniform_iff {n r : ℕ} (hr : 2 ≤ r) (wide : 2 * r + 1 ≤ n) :
    (∀ q, 3 ≤ q → q + (r - 1) ≤ n →
      ∃ k, r ≤ k ∧ k + r ≤ n ∧ JumpsAt (divisible n q) k) ↔ 3 * r ≤ n + 5 := by
  refine ⟨?_, fun hn _ hq => jump_sharp hr hq hn wide⟩
  intro all
  by_contra bad
  have hq : 3 ≤ r - 2 := by omega
  obtain ⟨m, lo, hi, h⟩ := jump_multiple hr hq (all _ hq (by omega))
  have next : r - 2 ∣ m - (r - 2) := Nat.dvd_sub h (dvd_refl _)
  have := Nat.le_of_dvd (by omega : 0 < m - (r - 2)) next
  omega

#print axioms layer_point
#print axioms jump_iff
#print axioms jump_multiple
#print axioms jump_fit
#print axioms jump_multiple_iff
#print axioms centre_iff
#print axioms jump_sharp
#print axioms jump_range
#print axioms jump_range_iff
#print axioms uniform_iff
end Audit151
