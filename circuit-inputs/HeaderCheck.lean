import Std

/- Integer parts of the layout and probability arguments.
   q = 2^p, a = log₂ L. No computation of a full payload is needed. -/
namespace HeaderCheck

def exponent (a j : Nat) := a*(15+j)
def wordBits (a j : Nat) := 128 * 2^a * 2^(exponent a j)

theorem sharedExponent (q : Nat) : exponent 1 (1+16*q) = exponent (1+q) 1 := by
  unfold exponent
  omega

theorem widths (q : Nat) : wordBits (1+q) 1 = 2^q * wordBits 1 (1+16*q) := by
  unfold wordBits
  rw [sharedExponent, Nat.pow_add]
  ac_rfl

theorem sharpExponent (a : Nat) :
    (2^a : Nat)^16 = 2^(exponent a 1) := by
  rw [← Nat.pow_mul]
  rfl

theorem evenRatio (q : Nat) (hq : 0 < q) : ∃ r, 2^q = 2*r := by
  cases q with
  | zero => omega
  | succ j => exact ⟨2^j, by rw [Nat.pow_succ,Nat.mul_comm]⟩

-- Swapping adjacent short words complements each run bit.
def runBit (i : Nat) : Nat := i%2
def swapPair (i : Nat) := if i%2 = 0 then i+1 else i-1
theorem swapChanges (i : Nat) : runBit (swapPair i) + runBit i = 1 := by
  unfold swapPair runBit
  split <;> omega

-- Every long word starts after an even number of short words.
theorem longStart (i r j : Nat) : runBit (i*(2*r)+j) = runBit j := by
  unfold runBit
  rw [show i*(2*r) = 2*(i*r) by ac_rfl]
  omega

-- Number of new possible divisors at the next exponent is at most
-- the number of pairs with a = 1 already present.
theorem atMostDouble (h : Nat) (hh : 16 ≤ h) : (h+1)/16 ≤ h-15 := by omega

-- Given x = 2^ν and a doubling of the header count, the factor in the
-- failure probability is ≤ 2*(x+1)/(4*x), strictly below 1.
theorem plateau (x : Nat) (hx : 1 < x) : 2*(x+1) < 4*x := by omega

theorem firstValid : 4*(2:Nat)^(1*(15+1)) = 262144 ∧ 2*262144 = (524288:Nat) := by decide

#print axioms sharedExponent
#print axioms widths
#print axioms sharpExponent
#print axioms evenRatio
#print axioms swapChanges
#print axioms longStart
#print axioms atMostDouble
#print axioms plateau
#print axioms firstValid
end HeaderCheck
