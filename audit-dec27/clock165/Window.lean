import Clock165

/-!
# A pair of powers of two for every polynomial clock exponent

Take A = tower (2^h - 1). Both 2^(A-1) and 2^A have logStar exactly
2^h. We choose n to be a power of two with exponent just above A/d.
The gap between d and any smaller multiplier then leaves room for all
h bits lost on dividing by logStar. The same n and t work for every
smaller positive multiplier and every certificate constant.
-/

namespace RamLinearTime.Clock165.Window

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- A height far enough above all the polynomial slack terms. -/
private theorem height (d : ℕ) (hd : 2 ≤ d) :
    ∃ h A : ℕ, A = tower (2^h - 1) ∧ 5 ≤ A ∧ (h + 4*d + 2)*d ≤ A := by
  let h := 16*d
  let A := tower (2^h - 1)
  have tall : 2^h ≤ A := by
    have above := lt_tower (2^h - 1)
    unfold A
    omega
  have large : (h + 4*d + 2)*d ≤ 2^h := by
    unfold h
    nlinarith [succ_sq_le_two_pow (16*d)]
  have five : 5 ≤ A := by
    have low : 3 ≤ h := by unfold h; omega
    exact (by decide : 5 ≤ 2^3).trans ((Nat.pow_le_pow_right two_pos low).trans tall)
  exact ⟨h, A, rfl, five, large.trans tall⟩

/-- The two powers lie strictly above the previous tower and at or below
the next one. No estimate on a real-valued iterated logarithm is used. -/
private theorem plateau {h A : ℕ} (tall : A = tower (2^h - 1)) (five : 5 ≤ A) :
    logStar (2^(A-1)) = 2^h ∧ logStar (2 * 2^(A-1)) = 2^h := by
  have gap : A < 2^(A-1) := by
    have sq := succ_sq_le_two_pow (A-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ A)] at sq
    nlinarith
  have low : 2^h - 1 < logStar (2^(A-1)) := by
    rw [lt_logStar_iff, ← tall]
    exact gap
  have high : logStar (2 * 2^(A-1)) ≤ 2^h := by
    apply logStar_le_iff.mpr
    have pos : 1 ≤ 2^h := Nat.two_pow_pos _
    calc
      2 * 2^(A-1) = 2^A := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ A)]
      _ = tower (2^h - 1 + 1) := by rw [tower_succ, ← tall]
      _ ≤ tower (2^h) := le_of_eq (by rw [Nat.sub_add_cancel pos])
  have both := logStar_mono (show 2^(A-1) ≤ 2 * 2^(A-1) by omega)
  omega

/-- The ceiling is exact when t is a known multiple of its iterated log. -/
private theorem exact_length {t m : ℕ} (two : 2 ≤ t)
    (factor : t = m * logStar t) (C : ℕ) : certificateLength C t = m*C := by
  have product : C*t = m*C*logStar t := by
    calc
      C*t = C*(m*logStar t) := congrArg (C * ·) factor
      _ = _ := by ring
  refine eq_of_forall_ge_iff fun k => ?_
  rw [certificateLength_le_iff two, product]
  exact ⟨fun le => Nat.le_of_mul_le_mul_right le (logStar_pos two),
    fun le => Nat.mul_le_mul_right _ le⟩

private theorem lengths {a b h : ℕ} (two : 2 ≤ 2^a) (room : b + h ≤ a)
    (stars : logStar (2^a) = 2^h ∧ logStar (2 * 2^a) = 2^h) :
    ∃ q : ℕ, 0 < q ∧ 2^b ∣ 2^a ∧ ∀ C : ℕ,
      certificateLength C (2^a) = q * 2^b * C ∧
      certificateLength C (2 * 2^a) = 2 * (q * 2^b * C) := by
  let q := 2^(a-(b+h))
  have factor : 2^a = q * 2^b * 2^h := by
    unfold q
    rw [← pow_add, ← pow_add, show a-(b+h)+b+h = a by omega]
  refine ⟨q, Nat.two_pow_pos _, ⟨q*2^h, ?_⟩, fun C => ⟨?_, ?_⟩⟩
  · rw [factor]
    ring
  · exact exact_length two (by rw [stars.1]; exact factor) C
  · have twice : 2 * 2^a = (2 * (q * 2^b)) * logStar (2 * 2^a) := by
      rw [stars.2, mul_assoc 2 (q * 2^b)]
      exact congrArg (2 * ·) factor
    rw [exact_length (by omega) twice C, mul_assoc 2 (q * 2^b) C]

/-- j gives the input length 2^j, hence the word width is c*(j+1).
In addition to the clock inequalities we ensure that the smaller clock's
exponent fits in the input length. -/
private theorem exponent {d h A : ℕ} (hd : 2 ≤ d) (five : 5 ≤ A)
    (large : (h + 4*d + 2)*d ≤ A) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ A-1 ∧ A ≤ j*d ∧ A-1 < 2^j ∧
      ∀ c : ℕ, c < d → c*(j+1) + h ≤ A-1 := by
  let j := A/d + 1
  have pos : 0 < d := by omega
  have low : h + 4*d + 2 ≤ A/d := (Nat.le_div_iff_mul_le pos).mpr large
  have upper : A < j*d := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have lower : A/d*d ≤ A := Nat.div_mul_le_self A d
  have room (c : ℕ) (hc : c < d) : c*(j+1) + h ≤ A-1 := by
    have mono := Nat.mul_le_mul_right (j+1) (show c+1 ≤ d from hc)
    have bound : c*(j+1) + h + 1 ≤ A := by
      unfold j at mono ⊢
      nlinarith
    omega
  have at_one := room 1 hd
  rw [one_mul] at at_one
  have four : 4*d ≤ j := by unfold j; omega
  have fits : j*d ≤ 2^j := by
    nlinarith [Nat.mul_le_mul_left j four, succ_sq_le_two_pow j]
  exact ⟨j, by omega, by omega, upper.le, by omega, room⟩

theorem exists_pair (d : ℕ) (hd : 2 ≤ d) :
    ∃ n t : ℕ, 2 ≤ n ∧ n ≤ t ∧ 2*t ≤ n^d ∧
      (∃ a : ℕ, t = 2^a ∧ 4 ≤ a ∧ a < n) ∧
      ∀ c : ℕ, 1 ≤ c → c < d → ∃ q : ℕ, 0 < q ∧ 2^(c*(n.log2+1)) ∣ t ∧
        ∀ C : ℕ, certificateLength C t = q * 2^(c*(n.log2+1)) * C ∧
          certificateLength C (2*t) = 2 * (q * 2^(c*(n.log2+1)) * C) := by
  obtain ⟨h, A, tall, five, large⟩ := height d hd
  obtain ⟨j, pos, small, big, fits, room⟩ := exponent hd five large
  have two : 2 ≤ 2^j := Nat.pow_le_pow_right two_pos pos
  have le : 2^j ≤ 2^(A-1) := Nat.pow_le_pow_right two_pos small
  have top : 2 * 2^(A-1) ≤ (2^j)^d := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ A), ← pow_mul]
    exact Nat.pow_le_pow_right two_pos big
  refine ⟨2^j, 2^(A-1), two, le, top, ⟨A-1, rfl, by omega, fits⟩, ?_⟩
  intro c _ hc
  rw [Nat.log2_two_pow]
  exact lengths (two.trans le) (room c hc) (plateau tall five)

#print axioms exists_pair
end RamLinearTime.Clock165.Window
