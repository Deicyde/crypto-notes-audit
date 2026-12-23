import Std

/- Standalone specifications for the arithmetic in audit finding 69. -/
namespace BoundsReview

def ExactEndpoints : Prop :=
  ∀ m β : Nat, 1 ≤ m →
    ((β ≤ 2^m ∧ ¬ (β+2 ≤ 2^m)) ↔ β = 2^m - 1 ∨ β = 2^m)

def LinearBound : Prop :=
  ∀ q m : Nat, 4 ≤ m → q < m → q*m + 2 ≤ 2^m

def PaperBound : Prop :=
  ∀ r t : Nat, 1 ≤ r → 1 ≤ t → 2^(4*t) + 2 ≤ 2^(8*r*t)

def GeneralBound : Prop :=
  ∀ r m : Nat, 1 < r → 2 ≤ m → 2^(m/r) + 2 ≤ 2^m

end BoundsReview
