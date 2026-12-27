import Std

namespace First
def lg (w : Nat) := (w-1).log2 + 1
def k (w : Nat) := 8*w*lg w
def n (w : Nat) := k w + 1
def N (w : Nat) := 1 + (w+1)*n w
def L (w : Nat) := 320*n w*w^2*lg w
def K (w : Nat) := k w + 2 + lg (w+3)
def A (w : Nat) := (1+w*n w)*L w*n w
def sums (w : Nat) := (A w+1)*L w
def W (w : Nat) := sums w + n w*L w
def extremes (w : Nat) := sums w + A w
def variables (w : Nat) := 12*(W w + sums w + extremes w + 1)*(K w + 1)
def clauses (w : Nat) :=
  W w * (2*K w-k w-2) + sums w * (4+28*K w) + extremes w * (8+60*K w) + 30*K w+4

def reduced (w : Nat) :=
  clauses w - ((A w+1)+(1+w*n w)*L w)*(8+60*K w)

set_option maxRecDepth 4096 in
theorem earlier : ∀ w ∈ List.range 133, 2 ≤ w → 2^(w-3) < reduced w ∧ reduced w ≤ clauses w := by
  have h : (List.range 133).all (fun w => decide (2 ≤ w → 2^(w-3) < reduced w ∧ reduced w ≤ clauses w)) = true := by
    decide +kernel
  exact fun w hw => of_decide_eq_true (List.all_eq_true.mp h _ hw)

theorem first : clauses 133 = 1086455745649249786092796824848962856624 ∧
    2^129 < reduced 133 ∧ reduced 133 < clauses 133 ∧ clauses 133 < 2^(133-3) := by decide +kernel

theorem admissible : 4 ≤ 133 ∧ 6*133 ≤ n 133 ∧ k 133 < n 133 ∧ 8*n 133*133 ∣ L 133 ∧
    4*N 133*L 133+4 ≤ 2^112 ∧ 22*n 133*133^2*112 ≤ L 133 := by decide +kernel

theorem scores : k 133 ≤ 3*2838 ∧
    (variables 133 * 2^2838 + 1) * (133 * (4 * N 133 + 2)^133) ≤ 2^k 133 := by decide +kernel

#print axioms earlier
#print axioms first
#print axioms admissible
#print axioms scores
end First
