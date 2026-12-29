import Std

/- Independent check of the arithmetic substitution in Auction.exists_perfect.
   count_messages and talk_eq are upstream lemmas, not assumptions about n here. -/
namespace Audit126

def result (x y : Nat) := min (2*x) (2*y+1)

theorem exactLength (N x y : Nat) (h : 2 ≤ N) (hx : x < N) (hy : y < N) :
    0 < 2*(N-1) ∧ min (result x y) (2*(N-1)) = result x y := by
  unfold result
  omega

theorem endpoint (N : Nat) (h : 2 ≤ N) :
    result (N-1) (N-1) = 2*(N-1) ∧
    result (N-1) (N-2) + 1 = result (N-1) (N-1) := by
  unfold result
  omega

theorem shortenOnce (N : Nat) (h : 2 ≤ N) :
    let r := 2*(N-1)-1
    min (result (N-1) (N-2)) r = min (result (N-1) (N-1)) r := by
  dsimp [result]
  omega

theorem singleton (x y : Nat) (hx : x < 1) (hy : y < 1) : result x y = 0 := by
  unfold result
  omega

#print axioms exactLength
#print axioms endpoint
#print axioms shortenOnce
#print axioms singleton
end Audit126
