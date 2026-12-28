import Time
import Constructor

/-! Nonconstructibility directly on the encoded input and output.
No RAM uniformity or speedup assumption is used. -/

namespace SizeDepth.ClockTest
open Complexity Effective.Virtual

theorem late_exact {j : ℕ} (h : test j = true) : budget (stage j) = lag j := by
  refine le_antisymm (max_le (max_le ((lower j).1.trans (large_lag j).le) (large_lag j).le) ?_) (late h)
  refine Finset.sup_le fun i _ => ?_
  unfold delayed
  split
  · next h' =>
      have hle := increasing.le_iff_le.mp h'.1
      rcases Nat.eq_or_lt_of_le hle with rfl|lt
      · exact le_rfl
      · exact (lag_le i).trans ((increasing.monotone lt).trans (large_lag j).le)
  · exact Nat.zero_le _

theorem zeros (n : ℕ) :
    (encode (List.replicate n false ++ [true])).length = 2*n+5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    have step (x : List Bool) : (encode (false :: x)).length = (encode x).length + 2 := by
      change (true :: false :: encode x).length = _
      simp
    rw [step,ih]
    omega

theorem binary_length (e : ℕ) :
    (encode (Binary.mk (2^e : ℕ))).length = 2*e+5 := by
  change (encode ((List.range ((2^e : ℕ).log2 + 1)).map (2^e : ℕ).testBit)).length = _
  have lo : (List.range e).map (2^e : ℕ).testBit = List.replicate e false := by
    have same := List.map_eq_replicate_iff (l := List.range e) (f := (2^e : ℕ).testBit) (b := false)
    rw [List.length_range] at same
    exact same.mpr fun i hi => by simp [(List.mem_range.mp hi).ne']
  rw [Nat.log2_two_pow,List.range_succ,List.map_append,lo]
  simpa using zeros e

theorem tag (j : ℕ) :
    (count (encode (Binary.mk (budget (stage j))))).val = 1 ↔ test j ≠ true := by
  change (encode (Binary.mk (budget (stage j)))).length % 4 = 1 ↔ _
  by_cases hb : test j = true
  · rw [late_exact hb, lag, binary_length]
    exact iff_of_false (by omega) (fun hn => hn hb)
  · rw [early hb]
    cases j with
    | zero => exact iff_of_true (by decide) hb
    | succ j =>
      rw [stage, binary_length]
      exact iff_of_true (by omega) hb

noncomputable def allowance (n : ℕ) := n + ⌈(budget n : ℝ) ^ (3/4:ℝ)⌉₊

theorem fails_at_stages (M : TuringMachine) (c N : ℕ) :
    ∃ j, N ≤ stage j ∧ ¬ M.Outputs (encode (stage j)) (encode (Binary.mk (budget (stage j))))
      (c * allowance (stage j) + c) := by
  let e := Fintype.equivFin (Control M)
  obtain ⟨j,big,wrong⟩ := diagonal (machine M e) (max N (3*c))
  refine ⟨j,(le_max_left ..).trans big,fun h => ?_⟩
  let n := stage j
  let x := List.replicate n false
  have hx : x.length = n := List.length_replicate
  have sim := simulate_from M e x (encode (Binary.mk (budget (stage j))))
    (c * allowance (stage j)+c) 0 (by rw [Nat.zero_add,hx]; exact h)
  rw [lift_init,tag] at sim
  apply wrong
  refine ⟨sim.2.trans (target_iff j hx).symm,fun mem => sim.1.of_le ?_⟩
  have he : budget n = n := early ((target_iff j hx).mp mem)
  have pos : 2 ≤ n := (lower j).1
  have b : 3*c ≤ n := (le_max_right ..).trans big
  have le : allowance n ≤ n+n := by
    unfold allowance
    rw [he]
    refine Nat.add_le_add_left (Nat.ceil_le.mpr ?_) _
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num : (3/4:ℝ) ≤ 1)
  calc
    _ ≤ c * (3*n) := by simpa [mul_add] using Nat.mul_le_mul_left c (show allowance n + 1 ≤ 3*n by omega)
    _ ≤ n^2 := by nlinarith [Nat.mul_le_mul_right n b]
    _ ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)

theorem no_constructor : ¬ ConstructibleIn budget allowance := by
  rintro ⟨M,c,h⟩
  obtain ⟨j,_,fails⟩ := fails_at_stages M c 0
  exact fails (h (stage j))

#print axioms late_exact
#print axioms zeros
#print axioms binary_length
#print axioms tag
#print axioms fails_at_stages
#print axioms no_constructor
end SizeDepth.ClockTest
