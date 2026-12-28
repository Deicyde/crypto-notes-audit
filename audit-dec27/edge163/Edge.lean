import Time

namespace SatTimeSpace.Edge

/-- A deterministic read-only machine comparing square-root sized blocks in parallel.
    Time and space each include one unit on empty input. -/
def cost (n : ℕ) := max (Nat.sqrt n) 1

def parallel : Model where
  Program := Unit
  Answers _ x b T s := problem x b ∧ cost x.length ≤ T ∧ cost x.length ≤ s

theorem budget (n : ℕ) (pos : 1 ≤ n) : (cost n : ℝ) ≤ (n : ℝ)^(1/2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  have h : cost n * cost n ≤ n := by
    unfold cost
    rcases Nat.le_total 1 (Nat.sqrt n) with le|le
    · rw [max_eq_left le]
      exact Nat.sqrt_le _
    · rw [max_eq_right le]
      exact pos
  exact_mod_cast h

theorem fast : parallel.SolvesIn problem (1/2) (1/2) :=
  ⟨(), 1, fun _ _ h hx => ⟨_, _, budget _ hx, budget _ hx, h, le_rfl, le_rfl⟩⟩

theorem overhead {n T s : ℕ} (ht : cost n ≤ T) (hs : cost n ≤ s) :
    4*n + 3 ≤ T*(s*16) ∧ 3 ≤ s*16 ∧ n+2 < 2^(s*16) := by
  unfold cost at ht hs
  have h : n < (n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
  have tt := Nat.mul_le_mul (show n.sqrt+1 ≤ 2*T by omega) (show n.sqrt+1 ≤ 2*s by omega)
  rw [Nat.mul_mul_mul_comm] at tt
  have b := Nat.mul_le_mul (show n.sqrt+1 ≤ 2^s by have := s.lt_two_pow_self; omega)
    (show n.sqrt+1 ≤ 2^s by have := s.lt_two_pow_self; omega)
  rw [← Nat.pow_add] at b
  have m := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s+s+2 ≤ s*16 by omega)
  rw [Nat.pow_add 2 (s+s) 2] at m
  rw [← Nat.mul_assoc]
  exact ⟨by omega, by omega, by omega⟩

theorem sim {x : List Bool} {b : Bool} {T s : ℕ} (h : parallel.Answers () x b T s) :
    RAM.Answers scan x b (T*(s*16)) (s*16) := by
  obtain ⟨hb, ht, hs⟩ := h
  obtain ⟨time, cells, bits⟩ := overhead ht hs
  exact (show bitOr x = b from hb) ▸ correct x time cells bits

theorem constant_factor : Shared.PolylogBounded (fun _ => 16) :=
  ⟨16, fun _ => Nat.le_add_left _ _⟩

theorem fixed (pad : Bool) : Rate.Fixed parallel pad 1 := by
  intro P
  refine ⟨scan, fun _ => 16, constant_factor, fun x b T s h => ?_⟩
  dsimp only
  rw [pow_one]
  have hi (a : ℕ) : a ≤ Rate.charge pad a := by cases pad <;> simp [Rate.charge]
  exact sim ⟨h.1,h.2.1.trans (hi T),h.2.2.trans (hi s)⟩

theorem formal : parallel.SimulatedByRAM := by
  refine ⟨1, fun _ => ⟨scan, fun _ => 16, constant_factor, fun x b T s h => ?_⟩⟩
  dsimp only
  rw [pow_one]
  exact sim ⟨h.1,h.2.1.trans (Nat.le_succ _),h.2.2.trans (Nat.le_succ _)⟩

theorem endpoint : (∀ pad, Rate.Fixed parallel pad 1) ∧ parallel.SimulatedByRAM ∧
    parallel.SolvesIn problem (1/2) (1/2) ∧ ¬ RAM.SolvesIn problem 1 1 :=
  ⟨fixed,formal,fast,no_linear_exact 1⟩

#print axioms budget
#print axioms fast
#print axioms overhead
#print axioms sim
#print axioms constant_factor
#print axioms fixed
#print axioms formal
#print axioms endpoint
end SatTimeSpace.Edge
