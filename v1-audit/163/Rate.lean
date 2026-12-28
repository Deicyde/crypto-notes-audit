namespace SatTimeSpace.Rate
open Shared Filter

/-- Use either the literal cost or a charge of at least one, as in finding 103. -/
def charge (pad : Bool) (t : ℕ) := if pad then max t 1 else t

def Fixed (M : Model) (pad : Bool) (k : ℕ) : Prop :=
  ∀ P, ∃ Q p, PolylogBounded p ∧ ∀ x b T s, M.Answers P x b T s →
    let H := (charge pad s)^k * p x.length
    RAM.Answers Q x b (charge pad T * H) H

theorem charged {pad : Bool} {a : ℝ} {n t : ℕ} (one : 1 ≤ (n : ℝ))
    (ha : pad = true → 0 ≤ a) (ht : (t : ℝ) ≤ (n : ℝ)^a) :
    (charge pad t : ℝ) ≤ (n : ℝ)^a := by
  cases pad
  · exact ht
  · simp only [charge, ite_true, Nat.cast_max, Nat.cast_one]
    exact max_le ht (Real.one_le_rpow one (ha rfl))

/-- Keep k fixed. Use the entire positive gap after paying k times the
    space exponent to absorb the polylogarithmic factor. -/
theorem transfer {M : Model} {A : Problem} {pad : Bool} {k : ℕ} {c e C E : ℝ}
    (sim : Fixed M pad k) (hc : pad = true → 0 ≤ c) (he : pad = true → 0 ≤ e)
    (room : e * k < min E (C - c)) (h : M.SolvesIn A c e) :
    RAM.SolvesIn A C E := by
  let d := min E (C - c)
  have slack : 0 < d - e * k := sub_pos.mpr room
  obtain ⟨P, n₀, solves⟩ := h
  obtain ⟨Q, p, small, works⟩ := sim P
  obtain ⟨n₁, growth⟩ := eventually_atTop.1 (eventually_polylog_le small slack)
  suffices RAM.SolvesIn A (c + d) d from
    this.mono (by dsimp [d]; linarith [min_le_right E (C - c)]) (min_le_left _ _)
  refine ⟨Q, n₀ + n₁ + 1, fun x b asked long => ?_⟩
  obtain ⟨T, s, ht, hs, ans⟩ := solves x b asked (by omega)
  have one : (1 : ℝ) ≤ x.length := by exact_mod_cast (by omega : 1 ≤ x.length)
  have pos : (0 : ℝ) < x.length := lt_of_lt_of_le zero_lt_one one
  have factor := growth x.length (by omega)
  have bound : (charge pad s : ℝ)^k * p x.length ≤ (x.length : ℝ)^d := calc
    _ ≤ ((x.length : ℝ)^e)^k * (x.length : ℝ)^(d - e * k) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (charged one he hs) _) factor
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast ((x.length : ℝ)^e) k, ← Real.rpow_mul pos.le]
      rw [← Real.rpow_add pos]
      congr 1
      ring
  refine ⟨_, _, ?_, ?_, works x b T s ans⟩ <;> push_cast
  · rw [Real.rpow_add pos]
    exact mul_le_mul (charged one hc ht) bound (by positivity) (by positivity)
  · exact bound

#print axioms transfer
end SatTimeSpace.Rate
