import Std

namespace Audit177

structure Choices where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool

def kept (x : Choices) : Nat :=
  x.a.toNat + x.b.toNat + x.c.toNat + x.d.toNat + x.e.toNat + x.f.toNat + x.g.toNat

def collisions (x : Choices) : Nat :=
  (x.a && x.b).toNat + (x.b && x.c).toNat + (x.c && x.d).toNat + (x.d && x.e).toNat +
  (x.e && x.f).toNat + (x.f && x.g).toNat + (x.g && x.a).toNat

theorem cycle (x : Choices) : kept x ≤ 3 + collisions x := by
  have test : ∀ a b c d e f g : Bool,
      kept ⟨a,b,c,d,e,f,g⟩ ≤ 3 + collisions ⟨a,b,c,d,e,f,g⟩ := by decide
  exact test x.a x.b x.c x.d x.e x.f x.g

theorem packed (xs : List Choices) :
    (xs.map kept).sum ≤ 3*xs.length + (xs.map collisions).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
    have := cycle x
    omega

/-- Integer form of the first-order estimate for powers. -/
theorem bernoulli (a t : Nat) : (a+1)^(t+1) ≤ a^(t+1) + (t+1)*(a+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ext := Nat.mul_le_mul_right (a+1) ih
    rw [Nat.add_mul, Nat.mul_add (a^(t+1)), Nat.mul_one,
      Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_succ, ← Nat.pow_succ] at ext
    have small := Nat.pow_le_pow_left (Nat.le_succ a) (t+1)
    rw [Nat.succ_mul (t+1)]
    simp only [Nat.succ_eq_add_one] at ext small ⊢
    omega

/-- D = 40d. For every 1 ≤ j=t+1 ≤ d, multiply the target
    cylinder inequality by 40 and absorb the denominator. -/
theorem scale {a D r t count S : Nat} (eq : a+1 = r*D) (room : 40*(t+1) ≤ D)
    (cap : count * a^(t+1) ≤ S * D^(t+1)) :
    count * (40*r) * r^t ≤ 40*S + count * r^t := by
  have dp : 0 < D := by omega
  have q := Nat.mul_le_mul_left 40 (bernoulli a t)
  rw [Nat.mul_add, ← Nat.mul_assoc 40 (t+1)] at q
  have b := Nat.le_trans q (Nat.add_le_add_left (Nat.mul_le_mul_right _ room) _)
  rw [eq, Nat.mul_pow, Nat.mul_pow, Nat.pow_succ r t, Nat.mul_comm (r^t) r,
    ← Nat.mul_assoc 40, ← Nat.mul_assoc 40, Nat.mul_left_comm D, Nat.mul_comm D, ← Nat.pow_succ] at b
  have c := Nat.mul_le_mul_left count b
  rw [Nat.mul_add count, ← Nat.mul_assoc count, ← Nat.mul_assoc count, Nat.mul_left_comm count 40,
    ← Nat.mul_assoc count (r^t)] at c
  rw [Nat.mul_left_comm count 40 (a^(t+1))] at c
  have h := Nat.le_trans c (Nat.add_le_add_right (Nat.mul_le_mul_left 40 cap) _)
  rw [← Nat.mul_assoc 40 S, ← Nat.add_mul] at h
  rw [Nat.mul_left_comm 40 count r] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos dp)

theorem line_bound {r S a D t count : Nat}
    (pos : 0 < r) (eq : a+1 = r*D) (room : 40*(t+1) ≤ D)
    (cap : count * a^(t+1) ≤ S * D^(t+1))
    (support : 32*S ≤ 32*r^(t+1+1) + 7*r^(t+1)) : count ≤ r := by
  apply Classical.byContradiction
  intro bad
  have h := scale eq room (Nat.le_trans (Nat.mul_le_mul_right _ (show r+1 ≤ count by omega)) cap)
  rw [Nat.succ_mul, Nat.succ_mul r (r^t), Nat.add_mul, Nat.mul_left_comm r 40 r,
      Nat.mul_assoc 40, Nat.mul_assoc 40, Nat.mul_assoc r, Nat.mul_comm r (r^t),
      ← Nat.pow_succ, Nat.mul_comm r (r^t.succ), ← Nat.pow_succ] at h
  simp only [Nat.succ_eq_add_one] at h
  have u : r^t ≤ r^(t+1) := Nat.pow_le_pow_right pos (by omega)
  have v : 0 < r^(t+1) := Nat.pow_pos pos
  omega

theorem impossible {r S a D t deleted : Nat} (xs : List Choices)
    (pos : 0 < r) (eq : a+1 = r*D) (room : 40*(t+1) ≤ D)
    (size : a^(t+1) ≤ S * D^(t+1))
    (blocks : 16 * xs.length = r^t)
    (balance : 2*(S+deleted)+7*xs.length = 2*r^(t+1)+2*(xs.map kept).sum)
    (pay : (xs.map collisions).sum ≤ deleted) : False := by
  have lower := scale eq room (count := 1) (by rw [Nat.one_mul]; exact size)
  rw [Nat.one_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm r, ← Nat.pow_succ] at lower
  simp only [Nat.succ_eq_add_one] at lower
  have p := packed xs
  have n : 0 < r^t := Nat.pow_pos pos
  omega

#print axioms cycle
#print axioms packed
#print axioms bernoulli
#print axioms scale
#print axioms line_bound
#print axioms impossible
end Audit177
