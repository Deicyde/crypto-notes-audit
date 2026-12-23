import Std

/-!
Finite arithmetic for the last section of Exponent.md.
This file uses no upstream modules. All comparisons are proved by kernel reduction.
-/

namespace RankConstants

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def fieldBound (d : Nat) := 2*(4*d^2*2^d)^(d-1)
def ext (d : Nat) := Nat.log2 (fieldBound d - 1) + 1
def places (d : Nat) := d*(ext d-1) + 1
def degree (d : Nat) : Nat := if d ≤ 5 then 8 else if d ≤ 36 then 16 else 32

def packet (d q : Nat) := (q+1)^(d/q)*(d%q+1)
def tower (d : Nat) : Nat :=
  packet d 2 * packet d 4 * packet d 16 *
  (if degree d ≥ 16 then packet d 256 else 1) *
  (if degree d ≥ 32 then packet d 65536 else 1)
def orbits (d : Nat) := (places d + degree d - 1) / degree d

def checks (d : Nat) : Bool :=
  decide (2^(ext d-1) < fieldBound d ∧ fieldBound d ≤ 2^ext d ∧
    places d ≤ orbits d * degree d ∧ orbits d * degree d ≤ 2^(degree d)-2^(degree d/2) ∧
    4*d*2^d*orbits d*tower d < 3*16^(d+1))

theorem allSmall : ∀ i : Fin 62, checks (i.val+2) = true := by decide +kernel

theorem dyadic (v : Nat) (hv : 6 ≤ v) : 3*(5+10*(v+1)) < 4*2^v := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hv
  induction v with
  | zero => decide
  | succ n ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

theorem square (n : Nat) : n^2 ≤ 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have t := Nat.lt_two_pow_self (n := n)
    have step : (n+1)^2 = n^2+2*n+1 := by
      simp [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [step, Nat.pow_succ 2 (n+1)]
    have j := Nat.pow_succ 2 n
    omega

end RankConstants
#print axioms RankConstants.allSmall
#print axioms RankConstants.dyadic
#print axioms RankConstants.square
