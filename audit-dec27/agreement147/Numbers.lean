import Std
namespace Numbers147
def next (n k c : Nat) := c*(n-k)/(k+1)
def advance (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => next n k (advance n k)
def total (n k c : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => c + total n (k+1) (next n k c) m
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem enough :
    99 * 2^999 ≤ 100 * total 999 452 (advance 999 452) 96 := by decide +kernel
#print axioms enough
end Numbers147
