import Upper
import AllLengths
import Fraction

/- Every sufficiently large modulus forces a delay beyond n=q.
   The chosen scale is the same for the ordinary and the moving tests. -/
namespace Audit151
open Majority Filter

theorem last_band (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ n → n - Nat.log 16 n ≤ q →
      (L (divisible n q) : ℝ) < c * n ^ 2 :=
  eventually_subquadratic upperAll hc

def Works (c : ℝ) (q N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → c * n ^ 2 * gain n ≤ L (divisible n q)

noncomputable def first (c : ℝ) (q : ℕ) : ℕ := sInf {N | Works c q N}

def start (q : ℕ) := max 5 ((4 * (q - 1) + 2) / 3)

theorem delay (c : ℝ) (hc : 0 < c) :
    ∀ᶠ q : ℕ in atTop, ∀ N, Works c q N → q + Nat.log 16 q < N := by
  obtain ⟨N₀, fail⟩ := eventually_atTop.1 (last_band c hc)
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 2] with q hq two
  let n := q + Nat.log 16 q
  have ge : q ≤ n := Nat.le_add_right ..
  have small := fail n (hq.trans ge) q ge (by have := Nat.log_mono_right (b := 16) ge; unfold n at *; omega)
  have one : 1 ≤ gain n := Real.one_le_rpow
    ((Real.logb_self_eq_one (b := 2) one_lt_two).symm.le.trans
      (Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast two.trans ge))) (by norm_num)
  intro N works
  refine lt_of_not_ge fun h => small.not_ge ?_
  exact (le_mul_of_one_le_right (by positivity) one).trans (works n h)

def Window : Prop :=
  ∃ c > (0 : ℝ), (∀ q : ℕ, 3 ≤ q → Works c q (first c q) ∧ first c q ≤ start q) ∧
    ∀ᶠ q : ℕ in atTop, q + Nat.log 16 q < first c q

theorem window_of_wide (wide : WideCount) : Window := by
  obtain ⟨c, pos, bound⟩ := wide
  have valid (q : ℕ) (hq : 3 ≤ q) : Works c q (first c q) ∧ first c q ≤ start q := by
    have ok : Works c q (start q) := by
      intro n le
      unfold start at le
      exact bound n q (by omega) hq (by omega)
    have mem : start q ∈ {N | Works c q N} := ok
    exact ⟨Nat.sInf_mem ⟨_,mem⟩, Nat.sInf_le mem⟩
  refine ⟨c, pos, valid, ?_⟩
  filter_upwards [eventually_ge_atTop 3, delay c pos] with q hq h
  exact h _ (valid q hq).1

theorem comparison_of_wide (wide : WideCount) : CountingBound ∧
    ¬∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 3 ≤ q → q ≤ n - Nat.log 16 n →
      c * n ^ 2 * gain n ≤ L (divisible n q) :=
  ⟨fixed_count wide, no_uniform_cutoff upper⟩

#print axioms last_band
#print axioms delay
#print axioms window_of_wide
#print axioms comparison_of_wide
end Audit151
