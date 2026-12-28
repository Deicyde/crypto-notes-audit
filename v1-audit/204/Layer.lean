import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- The signed integer recurrence for b^r r! times the coefficient at level r.
   Its value at N = 1 is a small positive residue when N is 1 modulo Q. -/
namespace BucketLayer

def scaled (b N : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => (b-2)*N
  | r+2 => (b-2)*N*scaled b N (r+1) +
      b^2*((r:ℤ)+1)*((r:ℤ)+4-N)*scaled b N r

theorem reduce {N Q : ℤ} (b : ℤ) (hN : N ≡ 1 [ZMOD Q]) :
    ∀ r, scaled b N r ≡ scaled b 1 r [ZMOD Q]
  | 0 => by simp [scaled]
  | 1 => by rw [scaled, scaled]; exact hN.mul_left _
  | r+2 => by
    rw [scaled, scaled]
    exact ((hN.mul_left _).mul (reduce b hN (r+1))).add
      (((hN.sub_left _).mul_left _).mul (reduce b hN r))

theorem bounds {b : ℤ} (hb : 3 ≤ b) : ∀ r : ℕ,
    (∀ j : ℕ, j < r → b-2 + (j:ℤ)*(j+2) ≤ b^2) →
    0 < scaled b 1 r ∧ scaled b 1 r ≤ (b^2)^r
  | 0, _ => by simp [scaled]
  | 1, _ => by simp only [scaled, mul_one, pow_one]; constructor <;> nlinarith
  | r+2, small => by
    obtain ⟨p,hp⟩ := bounds hb (r+1) fun j hj => small j (by omega)
    obtain ⟨q,hq⟩ := bounds hb r fun j hj => small j (by omega)
    have h := small (r+1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h
    have pos : 0 < b-2 := by omega
    rw [scaled, mul_one, show (r:ℤ)+4-1 = (r:ℤ)+1+2 by ring]
    constructor
    · positivity
    calc
      _ ≤ (b-2)*(b^2)^(r+1) + b^2*((r:ℤ)+1)*((r:ℤ)+1+2)*(b^2)^r :=
        add_le_add (mul_le_mul_of_nonneg_left hp pos.le) (mul_le_mul_of_nonneg_left hq (by positivity))
      _ = (b-2 + ((r:ℤ)+1)*((r:ℤ)+1+2))*(b^2)^(r+1) := by ring
      _ ≤ b^2*(b^2)^(r+1) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring

theorem not_divisible {b N Q : ℤ} {r : ℕ} (hb : 3 ≤ b) (hN : N ≡ 1 [ZMOD Q])
    (small : ∀ j : ℕ, j < r → b-2 + (j:ℤ)*(j+2) ≤ b^2)
    (room : (b^2)^r < Q) : ¬Q ∣ scaled b N r := by
  intro h
  have d := (reduce b hN r).dvd_iff.mp h
  obtain ⟨pos, upper⟩ := bounds hb r small
  exact (not_lt_of_ge (Int.le_of_dvd pos d)) (upper.trans_lt room)

/-- Clearing any number of factors of two cannot supply the missing
    divisor in the pair count, even after multiplying by the layer factor. -/
theorem obstruction {K e n r : ℕ} (bits : ℕ) (prime : e.Prime) (multiple : e ∣ n)
    (active : K ≤ n) (field : K < e) (degree : 2 ≤ K) (layer : r ≤ K)
    (gap : 2*K*r+1 < e) :
    ¬(2^e-1 : ℕ) ∣ (2^bits * (2^(n-K)-1)) * (scaled ((2:ℤ)^K) ((2:ℤ)^n) r).natAbs := by
  have cmp : Nat.Coprime e (n-K) := by
    rw [prime.coprime_iff_not_dvd, Nat.dvd_sub_iff_right active multiple]
    exact Nat.not_dvd_of_pos_of_lt (by omega) field
  have cp : Nat.Coprime (2^e-1) (2^(n-K)-1) := by
    rw [Nat.Coprime, Nat.pow_sub_one_gcd_pow_sub_one, cmp.gcd_eq_one]
    decide
  have odd : Nat.Coprime (2^e-1) 2 := by
    rw [Nat.coprime_two_right]
    obtain ⟨j,hj⟩ : ∃ j, e = j+1 := ⟨e-1, by omega⟩
    rw [hj, pow_succ]
    have hpos := Nat.two_pow_pos j
    exact ⟨2^j-1, by omega⟩
  have modN : (2:ℤ)^n ≡ 1 [ZMOD ((2^e-1 : ℕ) : ℤ)] := by
    have div : 2^e-1 ∣ 2^n-1 := by
      have := Nat.gcd_dvd_right (2^e-1) (2^n-1)
      rwa [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left multiple] at this
    have eq := ((Nat.modEq_iff_dvd' (Nat.two_pow_pos n)).mpr div).symm
    simpa using Int.natCast_modEq_iff.mpr eq
  have big : (K:ℤ) < 2^K := by exact_mod_cast (Nat.lt_two_pow_self (n := K))
  have small (j : ℕ) (hj : j < r) :
      (2:ℤ)^K - 2 + (j:ℤ)*(j+2) ≤ (2^K)^2 := by
    have low : (j:ℤ)+2 ≤ 2^K := by omega
    nlinarith
  have room : (((2:ℤ)^K)^2)^r < ((2^e-1 : ℕ) : ℤ) := by
    rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc, Nat.mul_comm K 2]
    have lt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) gap
    rw [pow_succ] at lt
    have pos := Nat.two_pow_pos (2*K*r)
    exact_mod_cast (show (2:ℕ)^(2*K*r) < 2^e-1 by omega)
  intro dv
  have bad := ((odd.pow_right bits).mul_right cp).dvd_of_dvd_mul_left dv
  exact not_divisible (by omega : 3 ≤ (2:ℤ)^K) modN small room (Int.natCast_dvd.mpr bad)

/-- Given the layer divisibility from the coefficient identity, its positive
    common denominator must be at least Q divided by b^(2r). -/
theorem magnitude {b N Q L : ℤ} {r : ℕ} (hb : 3 ≤ b) (hN : N ≡ 1 [ZMOD Q])
    (small : ∀ j : ℕ, j < r → b-2 + (j:ℤ)*(j+2) ≤ b^2)
    (positive : 0 < L) (divides : Q ∣ scaled b N r * L) : Q ≤ (b^2)^r * L := by
  obtain ⟨pos, upper⟩ := bounds hb r small
  exact (Int.le_of_dvd (mul_pos pos positive)
    (((reduce b hN r).mul_right L).dvd_iff.mp divides)).trans
    (mul_le_mul_of_nonneg_right upper positive.le)

#print axioms obstruction
#print axioms magnitude
end BucketLayer
