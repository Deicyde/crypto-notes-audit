import Std

/- Arithmetic for the two comparisons of finite-dimensional Gaussian laws. -/
namespace Smooth216

def qNum : Nat := 4087
def qDen : Nat := 4096
def original : Nat := 2 ^ 18
def shortened : Nat := 48000
def sites (r : Nat) : Nat := 3 * 2 ^ r - 2

/-- Distances from the center and from the site being evaluated. -/
theorem core {n r a b : Nat} (hn : 2*r ≤ n) (hab : a ≤ r+b) (hba : b ≤ r+a) :
    (a ≤ n-r → b ≤ n) ∧ (a > n-r → b > n-2*r) := by omega

/-- The bound 3 M q^(n-2r) / σ² at the original parameters, with σ = 1/8. -/
theorem smooth300 :
    3 * sites 300 * 64 * qNum ^ (original - 600) * 2 ^ 519 <
      qDen ^ (original - 600) := by decide +kernel

/-- For an arc at off-path distance k, both inputs must contain that arc. -/
theorem along {j d k n : Nat} (hj : j ≤ d) (hk : 0 < k) :
    ((k + j ≤ n ∧ k + (d-j) ≤ n) ↔ k ≤ n - max j (d-j)) ∧
    (k + j - 1) + (k + (d-j) - 1) = 2*(k-1) + d := by omega

def branches : Nat → List Nat
  | 0 => [3]
  | m+1 => 2 :: 2 :: List.replicate m 1

theorem branchCount (d : Nat) :
    (branches d).length = d+1 ∧ (branches d).sum = d+3 := by
  cases d with
  | zero => decide
  | succ m =>
    have ones : (List.replicate m 1).sum = m := by
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.add_comm]
    simp only [branches, List.length_cons, List.length_replicate, List.sum_cons, ones]
    exact ⟨trivial, by omega⟩

/-- Ordered pairs at distance zero. -/
theorem diagonal (r : Nat) : sites r ≤ 6 * 2 ^ r := by unfold sites; omega

/-- Distance 2(h+1), with two distinct first steps at the middle vertex. -/
theorem evenPairs (r h : Nat) (hr : h+1 ≤ r) :
    sites (r-(h+1)) * 6 * 2^(h+h) ≤ 6 * 2^(r+(h+1)) := by
  have b : sites (r-(h+1)) ≤ 3 * 2^(r-(h+1)) := Nat.sub_le _ _
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 6 b)) ?_
  rw [Nat.mul_right_comm (3 * _) 6 _, Nat.mul_assoc 3, ← Nat.pow_add,
    show r+(h+1) = r-(h+1)+(h+h)+2 by omega, Nat.pow_add _ _ 2]
  omega

/-- Distance 2h+1, with two orders for the ends of the middle edge. -/
theorem oddPairs (r h : Nat) (hr : h ≤ r) :
    (sites (r-h) - 1) * 2 * 2^(h+h) ≤ 6 * 2^(r+h) := by
  have b : sites (r-h) - 1 ≤ 3 * 2^(r-h) := by unfold sites; omega
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 b)) ?_
  rw [Nat.mul_right_comm (3 * _) 2 _, Nat.mul_assoc 3, ← Nat.pow_add,
    show r-h+(h+h) = r+h by omega]
  omega

theorem rate : (7 * qDen)^2 < 2 * (5 * qNum)^2 := by decide +kernel

/-- Twice the infinite weighted sum starting with (d+3)^2 at weight one. -/
def tail (d : Nat) : Nat := 7 * (d^2 + 11*d + 39)

theorem tailStep (d : Nat) : 7 * tail d = 14 * (d+3)^2 + 5 * tail (d+1) := by
  unfold tail
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

/-- For m≥1, mass m / 7^(m-1) sums (d+3)^2 (5/7)^d over d<m. -/
def mass : Nat → Nat
  | 0 => 0
  | m+1 => 7 * mass m + (m+3)^2 * 5^m

theorem sumIdentity (m : Nat) : 14 * mass m + 5^m * tail m = 273 * 7^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [mass, Nat.pow_succ 5, Nat.pow_succ 7]
    have step := tailStep m
    calc
      _ = 7 * (14 * mass m) + 5^m * (14 * (m+3)^2 + 5 * tail (m+1)) := by
        simp only [Nat.mul_add]
        ac_rfl
      _ = _ := by rw [← step, Nat.mul_left_comm (5^m) 7, ← Nat.mul_add, ih]; ac_rfl

theorem sumBound (m : Nat) : 2 * mass (m+1) ≤ 273 * 7^m := by
  have h := sumIdentity (m+1)
  rw [Nat.pow_succ 7, ← Nat.mul_assoc] at h
  omega

theorem factors : 6 * 273 = 2 * 819 ∧ 819 < 2^10 ∧ 64^2 < 8 * 23^2 ∧
    300 + 10 = 2 * 155 ∧ 242 + 10 = 2 * 126 := by decide +kernel

theorem law300 : 23 * 2^155 * qNum^original * 2^672 < qDen^original := by decide +kernel
theorem law242 : 23 * 2^126 * qNum^shortened * 10^7 < 3 * qDen^shortened := by decide +kernel

/-- All probabilities in this test use a denominator of ten million. -/
theorem certificate :
    10^7 - 4599418 - 4599386 + 3 = 801199 ∧
    5000000 - 4999976 + 3 = 27 ∧ 5000000 ≤ 5000007 ∧
    801199 < 801200 ∧ 27 < 100 := by decide +kernel

def radius : Nat := shortened + 241
theorem transfer :
    2 * (radius + 16 + 2) = 96518 ∧
    (3 * 801199 + 2 * 27) * 2^16 + 2 * 10^7 < 2 * 1202000 * 2^16 := by decide +kernel

theorem varianceTransfer :
    radius + 32 = 48273 ∧ 3 * (10^7)^2 < 4 * 2^32 * 140^2 ∧
    2 * 10^7 < 2^48273 ∧
    3 * 801199 + 2 * (27 + 140 + 1) < 2 * 1202000 := by decide +kernel

#print axioms core
#print axioms smooth300
#print axioms along
#print axioms branchCount
#print axioms diagonal
#print axioms evenPairs
#print axioms oddPairs
#print axioms rate
#print axioms tailStep
#print axioms sumIdentity
#print axioms sumBound
#print axioms factors
#print axioms law300
#print axioms law242
#print axioms certificate
#print axioms transfer
#print axioms varianceTransfer
end Smooth216
