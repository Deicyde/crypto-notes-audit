import Std

/-! A majorant for the squared-distance ball, and a uniform exponential
rate for the small fibers. Unit displacements cost one, displacements
of size j ≥ 2 cost at least 2j. -/
namespace Fibers183.Palette
set_option maxHeartbeats 1000000

/-- Sum f(d) + f(d−2) + ... with at most k terms. -/
def series (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, d => f d + if 2 ≤ d then series f k (d-2) else 0

def one (f : Nat → Nat) (d : Nat) := if 1 ≤ d then f (d-1) else 0
def more (f : Nat → Nat) (d : Nat) := if 4 ≤ d then series f d (d-4) else 0

/-- Add one coordinate of a signed displacement. -/
def ball : Nat → Nat → Nat
  | 0, _ => 1
  | m+1, d => ball m d + 2*one (ball m) d + 2*more (ball m) d

theorem series_bound {A B : Nat} {f : Nat → Nat} (good : ∀ d, A*f d ≤ B*3^d)
    (k d : Nat) : 8*(A*series f k d) ≤ 9*(B*3^d) := by
  induction k generalizing d with
  | zero => simp [series]
  | succ k ih =>
    rw [series, Nat.mul_add]
    have base := good d
    split
    · rename_i hd
      have less := ih (d-2)
      have shift : B*3^d = 9*(B*3^(d-2)) := by
        calc
          _ = B*3^(d-2+2) := by rw [Nat.sub_add_cancel hd]
          _ = _ := by rw [Nat.pow_add]; grind
      omega
    · rw [Nat.mul_zero]
      omega

theorem units {A B : Nat} {f : Nat → Nat} (good : ∀ d, A*f d ≤ B*3^d)
    (d : Nat) : 3*(A*one f d) ≤ B*3^d := by
  unfold one
  split
  · rename_i hd
    have shift : B*3^d = 3*(B*3^(d-1)) := by
      calc
        _ = B*3^(d-1+1) := by rw [Nat.sub_add_cancel hd]
        _ = _ := by rw [Nat.pow_succ]; grind
    rw [shift]
    exact Nat.mul_le_mul_left _ (good _)
  · simp

theorem tails {A B : Nat} {f : Nat → Nat} (good : ∀ d, A*f d ≤ B*3^d)
    (d : Nat) : 72*(A*more f d) ≤ B*3^d := by
  unfold more
  split
  · rename_i hd
    have less := series_bound good d (d-4)
    have shift : B*3^d = 81*(B*3^(d-4)) := by
      calc
        _ = B*3^(d-4+4) := by rw [Nat.sub_add_cancel hd]
        _ = _ := by rw [Nat.pow_add]; grind
    omega
  · simp

theorem palette (m d : Nat) : 36^m * ball m d ≤ 61^m * 3^d := by
  induction m generalizing d with
  | zero => simp [ball]; exact Nat.pow_pos (by decide)
  | succ m ih =>
    have h0 := ih d
    have h1 := units ih d
    have h2 := tails ih d
    rw [ball,Nat.pow_succ,Nat.pow_succ 61]
    rw [show 36^m * 36 * (ball m d + 2*one (ball m) d + 2*more (ball m) d) =
      36*(36^m*ball m d) + 72*(36^m*one (ball m) d) + 72*(36^m*more (ball m) d) by grind]
    rw [show 61^m * 61 * 3^d = 61*(61^m*3^d) by grind]
    omega

/-- After q^d ≥ 4^m/q, the remaining ratio is
(101·61/(100·36·4))^m (3·267²/200²)^d. -/
def a : Nat := 101*61
def b : Nat := 100*36*4
def r : Nat := 3*267^2
def s : Nat := 200^2

theorem base : 50*a^2*r ≤ 49*b^2*s := by decide

theorem ratio (m d : Nat) (short : 2*d ≤ m) :
    50^m * (a^m*r^d)^2 ≤ 49^m * (b^m*s^d)^2 := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le short
  have direct : 50*a^2 ≤ 49*b^2 := by decide
  have left := Nat.pow_le_pow_left direct k
  have right := Nat.pow_le_pow_left base (2*d)
  have together := Nat.mul_le_mul right left
  rw [eq]
  simp only [Nat.pow_add,Nat.mul_pow,← Nat.pow_mul] at together ⊢
  rw [Nat.mul_comm (2*d) 2, Nat.mul_comm k 2, Nat.mul_comm d 2]
  refine Nat.le_trans ?_ (Nat.le_trans together ?_) <;> apply Nat.le_of_eq <;> ac_rfl

#print axioms series_bound
#print axioms units
#print axioms tails
#print axioms palette
#print axioms base
#print axioms ratio
end Fibers183.Palette
