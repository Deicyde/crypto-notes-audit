/- Keep only the equivalence at one quadratic deadline per input.
   In particular, no requirement that the other tests ever halt. -/
def OneClock : Prop :=
  ∀ (U : Machine) (a : ℕ), ∃ (V : Machine) (C K : ℕ), ∀ x : Input,
    let t := (a + 1) * x.length ^ 2
    let m := certificateLength C t
    U.Outputs x.entries [1] t ↔
      ∃ y ∈ strings (2 ^ V.wordLength x.entries) m, Convinces V (K*m) x t y

theorem oneClock_of_speedup (h : Speedup) : OneClock := by
  intro U a
  let t (n : ℕ) := (a + 1) * n ^ 2
  have ht : Constructible t := fun _ _ _ => by dsimp only [t]; const_time
  have lower (n : ℕ) : n ≤ t n :=
    (Nat.le_self_pow two_ne_zero n).trans (Nat.le_mul_of_pos_left _ a.succ_pos)
  obtain ⟨d, upper⟩ := exists_lt_pow (n := Input.length) Input.two_le _ ht.le_pow
  obtain ⟨V, C, K, ok⟩ := h U d
  exact ⟨V, C, K, fun x => (ok x _ (lower _) (upper _).le).2⟩
