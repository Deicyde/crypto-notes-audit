  · have pos : 0 < m := by omega
    by_cases few : n ≤ 22
    · calc n ≤ 11 * m * 2 := by omega
        _ ≤ 11 * m * ⌈logb 2 n⌉₊ := Nat.mul_le_mul_left _ two
    by_cases mid : n ≤ 32
    · have three : 3 ≤ ⌈logb 2 n⌉₊ :=
        Nat.lt_ceil.2 ((lt_logb_iff_pow_lt one_lt_two (Nat.cast_pos.2 (by omega))).2
          (by norm_num; exact_mod_cast (show 4 < n by omega)))
      calc n ≤ 11 * m * 3 := by omega
        _ ≤ 11 * m * ⌈logb 2 n⌉₊ := Nat.mul_le_mul_left _ three
    have six : 6 ≤ ⌈logb 2 n⌉₊ :=
      Nat.lt_ceil.2 ((lt_logb_iff_pow_lt one_lt_two (Nat.cast_pos.2 (by omega))).2
        (by norm_num; exact_mod_cast (show 32 < n by omega)))
    calc n ≤ 11 * m * 6 := by omega
      _ ≤ 11 * m * ⌈logb 2 n⌉₊ := Nat.mul_le_mul_left _ six
