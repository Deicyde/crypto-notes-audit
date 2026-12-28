import Std

/- Coefficients of powers of xA+yB in a possibly noncommutative matrix
   ring. Only the constant and linear terms in x matter. -/
namespace Audit212

variable {M : Type} [Zero M] [OfNat M 1] [Add M] [Mul M]

structure Laws (R : Type) [Zero R] [OfNat R 1] [Add R] [Mul R] : Prop where
  mul_one : ∀ a : R, a * 1 = a
  one_mul : ∀ a : R, 1 * a = a
  mul_zero : ∀ a : R, a * 0 = 0
  add_zero : ∀ a : R, a + 0 = a
  mul_assoc : ∀ a b c : R, a*b*c = a*(b*c)
  add_assoc : ∀ a b c : R, a+b+c = a+(b+c)
  add_mul : ∀ a b c : R, (a+b)*c = a*c + b*c
  mul_add : ∀ a b c : R, a*(b+c) = a*b + a*c

def power (B : M) : Nat → M
  | 0 => 1
  | n+1 => power B n * B

def coeffX (A B : M) : Nat → M
  | 0 => 0
  | n+1 => coeffX A B n * B + power B n * A

def copies (C : M) : Nat → M
  | 0 => 0
  | n+1 => copies C n + C

theorem power_add (h : Laws M) (B : M) (j k : Nat) :
    power B (j+k) = power B j * power B k := by
  induction k with
  | zero => simp only [Nat.add_zero, power, h.mul_one]
  | succ k ih => rw [Nat.add_succ, power, ih, power, h.mul_assoc]

theorem product_rule (h : Laws M) (A B : M) (j k : Nat) :
    coeffX A B (j+k) = coeffX A B j * power B k + power B j * coeffX A B k := by
  induction k with
  | zero => simp only [Nat.add_zero, power, coeffX, h.mul_one, h.mul_zero, h.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, coeffX, ih, power_add h B j k]
    simp only [coeffX, power, h.mul_add, h.add_mul, h.mul_assoc, h.add_assoc]

theorem repeat_period (h : Laws M) (A B : M) (L p : Nat) (period : power B L = 1) :
    power B (p*L) = 1 ∧ coeffX A B (p*L) = copies (coeffX A B L) p := by
  induction p with
  | zero => simp only [Nat.zero_mul, power, coeffX, copies, and_self]
  | succ p ih =>
    rw [Nat.succ_mul, power_add h, product_rule h, ih.1, ih.2, period,
      h.one_mul, h.mul_one, h.one_mul, copies]
    exact ⟨rfl, rfl⟩

/-- The degree-e coefficient of z^s/(1−z)^2. -/
def shifted (e s : Nat) : Int :=
  if s ≤ e then (↑(e-s+1 : Nat) : Int) else 0

/-- Expand (1−z²)(1−z^d)^2/(1−z)^2 over the integers. -/
def raw (d e : Nat) : Int :=
  shifted e 0 - shifted e 2 - 2 * shifted e d + 2 * shifted e (d+2) +
    shifted e (2*d) - shifted e (2*d+2)

theorem cutoff_two (d : Nat) (hd : 2 ≤ d) :
    (∀ e, e < d → 0 < raw d e) ∧ raw d d = 0 := by
  constructor
  · intro e he
    simp only [raw, shifted, ite_eq_left (Nat.zero_le e), ite_eq_right (show ¬d ≤ e by omega),
      ite_eq_right (show ¬d+2 ≤ e by omega), ite_eq_right (show ¬2*d ≤ e by omega),
      ite_eq_right (show ¬2*d+2 ≤ e by omega)]
    split <;> omega
  · simp only [raw, shifted, ite_eq_left (Nat.zero_le d), ite_eq_left hd, ite_eq_left (Nat.le_refl d),
      ite_eq_right (show ¬d+2 ≤ d by omega), ite_eq_right (show ¬2*d ≤ d by omega),
      ite_eq_right (show ¬2*d+2 ≤ d by omega)]
    omega

/-- Varying the exponents after the pencil is fixed can force a zero
    coefficient matrix on the only surviving monomial. -/
theorem witness (h : Laws M) (A B : M) {p L : Nat} (hp : 2 ≤ p) (hL : 0 < L)
    (period : power B L = 1) (charP : ∀ C : M, copies C p = 0) :
    ∃ d : Nat, 2 ≤ d ∧ (∀ e, e < d → 0 < raw d e) ∧ raw d d = 0 ∧
      (∀ i j : Nat, i+j = d → i < 2 → j < d → i = 1 ∧ j = d-1) ∧
      coeffX A B d = 0 := by
  have hd := Nat.le_trans hp (Nat.le_mul_of_pos_right p hL)
  exact ⟨p*L, hd, (cutoff_two _ hd).1, (cutoff_two _ hd).2, by omega,
    Eq.trans (repeat_period h A B L p period).2 (charP _)⟩

#print axioms power_add
#print axioms product_rule
#print axioms repeat_period
#print axioms cutoff_two
#print axioms witness
end Audit212
