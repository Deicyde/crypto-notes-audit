import Std

namespace Length144

/-- Coefficient of x^k in (a + x)^n, by Pascal's recurrence. -/
def coeff (a : Nat) : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => a * coeff a n 0
  | n + 1, k + 1 => coeff a n k + a * coeff a n (k + 1)

abbrev choose (n k : Nat) := coeff 1 n k

theorem above (a n k : Nat) (h : n < k) : coeff a n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih => cases k with
    | zero => omega
    | succ k => rw [coeff, ih k (by omega), ih (k+1) (by omega), Nat.mul_zero]

theorem step (a n k : Nat) :
    n * coeff a n k = k * coeff a n k + a * (k+1) * coeff a n (k+1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [coeff]
  | succ n ih => cases k with
    | zero =>
      rw [coeff, coeff]
      have := ih 0
      grind
    | succ k =>
      rw [coeff, coeff]
      have := ih k
      have := ih (k+1)
      grind

theorem coefficient (n k : Nat) :
    coeff 10 n k = choose n k * 10^(n-k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose, coeff]
  | succ n ih => cases k with
    | zero =>
      simp only [choose, coeff, Nat.sub_zero, Nat.pow_succ, Nat.one_mul]
      rw [ih]
      unfold choose
      simp only [Nat.sub_zero]
      ac_rfl
    | succ k =>
      simp only [choose, coeff, Nat.succ_sub_succ_eq_sub, Nat.one_mul]
      rw [ih, ih]
      unfold choose
      by_cases h : n ≤ k
      · rw [above 1 n (k+1) (by omega), Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.add_zero]
      · rw [Nat.add_mul, show n-k = n-(k+1)+1 by omega, Nat.pow_succ]
        ac_rfl

def total (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => total n k + coeff 10 n k

theorem total_step (n k : Nat) : total (n+1) (k+1) = total n k + 10 * total n (k+1) := by
  induction k with
  | zero => simp [total, coeff]
  | succ k ih =>
    rw [total, ih, coeff, show total n (k+1+1) = total n (k+1) + coeff 10 n (k+1) by rfl, total]
    omega

theorem total_all (n : Nat) : total n (n+1) = 11^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_step, show total n (n+1+1) = total n (n+1) + coeff 10 n (n+1) by rfl, above 10 n (n+1) (by omega), ih, Nat.pow_succ]
    omega

theorem mode (s k : Nat) : coeff 10 (11*s) k ≤ coeff 10 (11*s) s := by
  by_cases h : k ≤ s
  · generalize hd : s-k = d
    induction d generalizing k with
    | zero => rw [show k = s by omega]; exact Nat.le_refl _
    | succ d ih =>
      have h' := step 10 (11*s) k
      have p := Nat.mul_le_mul_right (coeff 10 (11*s) k)
        (show k + 10*(k+1) ≤ 11*s by omega)
      rw [Nat.add_mul] at p
      apply Nat.le_trans _ (ih (k+1) (by omega) (by omega))
      apply Nat.le_of_mul_le_mul_left (c := 10*(k+1)) _ (by omega)
      omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s ≤ k by omega)
    subst k
    clear h
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      have h := step 10 (11*s) (s+d)
      have p := Nat.mul_le_mul_right (coeff 10 (11*s) (s+d))
        (show 11*s ≤ (s+d)+10*(s+d+1) by omega)
      rw [Nat.add_mul] at p
      rw [← Nat.add_assoc]
      apply Nat.le_trans _ ih
      apply Nat.le_of_mul_le_mul_left (c := 10*(s+d+1)) _ (by omega)
      omega

theorem peak (s : Nat) : 11^(11*s) ≤ (11*s+1) * choose (11*s) s * 10^(10*s) := by
  have h (m : Nat) : total (11*s) m ≤ m * coeff 10 (11*s) s := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      rw [total, Nat.succ_mul m]
      exact Nat.add_le_add ih (mode s m)
  have p := h (11*s+1)
  rw [total_all, coefficient, show 11*s-s = 10*s by omega, ← Nat.mul_assoc] at p
  exact p

theorem raiseRow (s n : Nat) : choose n s ≤ choose (n+1) s := by
  cases s with
  | zero => simp [choose, coeff]
  | succ k => simp only [choose, coeff, Nat.one_mul]; omega

theorem rowCost (s n : Nat) (h : 2*s ≤ n) : choose (n+1) s ≤ 2 * choose n s := by
  cases s with
  | zero => simp [choose, coeff]; omega
  | succ k =>
    have q := step 1 n k
    rw [Nat.one_mul] at q
    have p := Nat.mul_le_mul_right (coeff 1 n k) (show k + (k+1) ≤ n by omega)
    rw [Nat.add_mul] at p
    have u : coeff 1 n k ≤ coeff 1 n (k+1) := Nat.le_of_mul_le_mul_left
      (c := k+1) (by omega) (by omega)
    simp only [choose, coeff, Nat.one_mul]
    omega

theorem padded (s M : Nat) (h : 2*s ≤ M) :
    choose (11*s) s ≤ 2^(11*s - M) * choose M s := by
  have mono (i j : Nat) (hij : i ≤ j) : choose i s ≤ choose j s := by
    induction hij with
    | refl => exact Nat.le_refl _
    | step h ih => exact Nat.le_trans ih (raiseRow s _)
  have cost (d : Nat) : choose (M+d) s ≤ 2^d * choose M s := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Nat.pow_add_one', Nat.mul_assoc]
      exact Nat.le_trans (rowCost _ _ (by omega)) (Nat.mul_le_mul_left 2 ih)
  exact Nat.le_trans (mono _ _ (by omega)) (cost (11*s-M))

theorem growth (p : Nat) (hp : 100 ≤ p) : 10000000000 * p ≤ 2^p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hp
  induction d with
  | zero => decide
  | succ d ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

theorem amplify (a b c s : Nat) (h : 2^a * 10^b ≤ 11^c) :
    2^(a*s) * 10^(b*s) ≤ 11^(c*s) := by
  rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h s

theorem rate (s e : Nat) (h : 125*e ≤ 604*s) :
    2^e * 10^(10*s) ≤ 11^(11*s) := by
  have k : 2^604 * 10^1250 ≤ 11^1375 := by decide +kernel
  apply (Nat.pow_le_pow_iff_left (n := 125) (by decide)).mp
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      show 10*s*125 = 1250*s by omega, show 11*s*125 = 1375*s by omega]
  have f := amplify 604 1250 1375 s k
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) f

theorem count (M s E : Nat) (big : 100000 ≤ s) (room : 2*s ≤ M)
    (margin : 100 * (E + (11*s-M)) ≤ 483*s) :
    (s+1) * 2^E ≤ choose M s := by
  let p := s / 1000
  let d := 11*s-M
  have hg := growth p (by unfold p; omega)
  have h1 : 11*s+1 ≤ 2^p := by unfold p at *; omega
  have h2 : s+1 ≤ 2^p := by omega
  have h3 := rate s (p+p+E+d) (by unfold d p; omega)
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_add] at h3
  have h4 := Nat.le_trans h3 (peak s)
  have h5 := Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by decide))
  have h6 := Nat.le_trans h5 (Nat.mul_le_mul_left (11*s+1) (padded s M room))
  have h7 := Nat.mul_le_mul_right (2^d) (Nat.mul_le_mul_right (2^E) (Nat.mul_le_mul h1 h2))
  have h8 := Nat.le_trans h7 h6
  rw [Nat.mul_assoc, Nat.mul_assoc] at h8
  have h9 := Nat.le_of_mul_le_mul_left h8 (by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm (2^(11*s-M)) (choose M s)] at h9
  exact Nat.le_of_mul_le_mul_right h9 (Nat.pow_pos (by decide))

#print axioms step
#print axioms coefficient
#print axioms mode
#print axioms peak
#print axioms padded
#print axioms growth
#print axioms rate
#print axioms count

end Length144
