import Std

/-!
Exact transfer through a sampler and independent repetition.
All fractions below have a common denominator N for one trial.
The threshold d/N = 2^(-53) is the one in the source proof.
Theorems are conditional on the uniform-list comparison.
-/
namespace Coupling184

def nand (x y : Bool) : Bool := !(x && y)
def high (z : Bool) : Bool := nand z (nand z z)
def low (z : Bool) : Bool := nand (high z) (high z)
def chooseBit (x yes no : Bool) : Bool :=
  nand (nand x yes) (nand (nand x x) no)

theorem constants (z : Bool) : high z = true ∧ low z = false := by
  cases z <;> decide

theorem branch (x yes no : Bool) : chooseBit x yes no = (if x then yes else no) := by
  cases x <;> cases yes <;> cases no <;> decide

theorem table (op : Bool → Bool → Bool) (x y : Bool) :
    chooseBit x (chooseBit y (op true true) (op true false))
      (chooseBit y (op false true) (op false false)) = op x y := by
  cases x <;> cases y <;> simp [branch]

theorem failures (x d t : Nat) :
    (x+d)^t * (x+d) ≤ x^t * (x+d) + t*d*(x+d)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have mono := Nat.mul_le_mul_right ((x+d)*d)
      (Nat.pow_le_pow_left (Nat.le_add_right x d) t)
    calc
      (x+d)^(t+1)*(x+d) = (x+d)^t*(x+d)*(x+d) := by rw [Nat.pow_succ]
      _ ≤ (x^t*(x+d)+t*d*(x+d)^t)*(x+d) := Nat.mul_le_mul_right _ ih
      _ = x^t*x*(x+d) + x^t*((x+d)*d) + t*d*((x+d)^t*(x+d)) := by grind
      _ ≤ x^t*x*(x+d) + (x+d)^t*((x+d)*d) + t*d*((x+d)^t*(x+d)) :=
        Nat.add_le_add_right (Nat.add_le_add_left mono _) _
      _ = x^(t+1)*(x+d) + (t+1)*d*(x+d)^(t+1) := by
        rw [Nat.pow_succ, Nat.pow_succ]
        grind

/-- Any number of rounds chosen by the source's strict tail criterion. -/
theorem many (N d t : Nat) (scale : N = 2^53*d)
    (rounds : 2*(N-d)^t < N^t) : 2^52 < t := by
  have pos : 0 < N := by
    match t with
    | 0 => simp at rounds
    | k+1 =>
      by_cases hz : N = 0
      · simp [hz] at rounds
      · omega
  have cut : N-d+d = N := by omega
  have sum := failures (N-d) d t
  rw [cut] at sum
  have hit := Nat.mul_lt_mul_of_pos_right rounds pos
  rw [Nat.mul_assoc] at hit
  apply Nat.lt_of_not_ge
  intro short
  have twice : 2*(t*d) ≤ N := by
    have := Nat.mul_le_mul_right d short
    omega
  have budget := Nat.mul_le_mul_right (N^t) twice
  rw [Nat.mul_assoc, Nat.mul_comm N] at budget
  omega

/-- a = fair acceptances, r = list rejections, scaled to N. -/
theorem invert (N d t a r : Nat) (scale : N = 2^53*d)
    (rounds : 2*(N-d)^t < N^t) (fair : r+2*a ≤ 2*N)
    (good : N^t ≤ 2*a^t) : 2^52*r < N := by
  have reach : N-d < a := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.pow_le_pow_left h t
    omega
  omega

/-- A constant-size exact comparison, for the other verifier. -/
theorem sixteen (a N : Nat) (small : 17*a < 16*N) :
    2*a^16 < N^16 := by
  have pos : 0 < N := by omega
  have p := Nat.pow_lt_pow_left small (by decide : 16 ≠ 0)
  rw [Nat.mul_pow, Nat.mul_pow] at p
  apply Nat.lt_of_mul_lt_mul_right (a := 17^16)
  have m := Nat.mul_lt_mul_of_pos_right (by decide : 2*16^16 < 17^16)
    (Nat.pow_pos (n := 16) pos)
  rw [Nat.mul_assoc] at m
  rw [Nat.mul_assoc, Nat.mul_comm (a^16), Nat.mul_comm (N^16)]
  omega

theorem blocks (a N k t : Nat) (kpos : 0 < k) (room : 16*k ≤ t)
    (small : 17*a < 16*N) : 2^k*a^t < N^t := by
  have p := Nat.pow_lt_pow_left (sixteen a N small) (Nat.ne_of_gt kpos)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at p
  have pos : 0 < N := by omega
  have tail := Nat.pow_le_pow_left (show a ≤ N by omega) (t-16*k)
  have eq : 16*k+(t-16*k) = t := by omega
  calc
    2^k*a^t = 2^k*a^(16*k)*a^(t-16*k) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, eq]
    _ ≤ 2^k*a^(16*k)*N^(t-16*k) := Nat.mul_le_mul_left _ tail
    _ < N^(16*k)*N^(t-16*k) := Nat.mul_lt_mul_of_pos_right p (Nat.pow_pos pos)
    _ = N^t := by rw [← Nat.pow_add, eq]

/-- Same table. The two selectors, and their numbers of rounds, may differ.
The list comparison uses the bound in robust184, with slack for the first
verifier's allowed loss. The exponent is a variable to avoid computing 2^k. -/
theorem other (N d t u a b r s k : Nat) (scale : N = 2^53*d)
    (rounds : 2*(N-d)^t < N^t) (rounds' : 2*(N-d)^u < N^u)
    (fair : r+2*a ≤ 2*N) (fair' : s+2*b ≤ 2*N)
    (separation : (2^42-(2^20+1))*N < 8*2^42*(r+s))
    (good : N^t ≤ 2*a^t) (exponent : k = 2^48) : 2^k*b^u < N^u := by
  have lowFirst := invert N d t a r scale rounds fair good
  have lower : 12499997*N < 100000000*s := by omega
  have enough := many N d u scale rounds'
  exact blocks b N k u (by omega) (by omega) (by omega)

/-- Different tables. D of the M aligned symbol positions disagree. -/
theorem apart (N d t u a b r s D M : Nat) (scale : N = 2^53*d)
    (rounds : 2*(N-d)^t < N^t) (rounds' : 2*(N-d)^u < N^u)
    (fair : r+2*a ≤ 2*N) (fair' : s+2*b ≤ 2*N)
    (separation : 2^52*r ≤ N → 2^52*s ≤ N → 62499*M < 62500*D)
    (good : N^t ≤ 2*a^t) (good' : N^u ≤ 2*b^u) :
    62499*M < 62500*D :=
  separation (Nat.le_of_lt (invert N d t a r scale rounds fair good))
    (Nat.le_of_lt (invert N d u b s scale rounds' fair' good'))

#print axioms constants
#print axioms branch
#print axioms table
#print axioms failures
#print axioms many
#print axioms invert
#print axioms sixteen
#print axioms blocks
#print axioms other
#print axioms apart

end Coupling184
