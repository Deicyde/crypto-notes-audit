noncomputable section
namespace MALowerBound.Dynamic
open Polynomial
variable {F : Type} [Field F] {M I D : ℕ}

/-- All three choices are functions of the current point, made before the new scalar is sampled. -/
structure Rule (F : Type) (M : ℕ) where
  left : (Fin M → F) → Fin M → F
  right : (Fin M → F) → Fin M → F
  multiply : (Fin M → F) → Bool

def Rule.apply (s : Rule F M) (f : (Fin M → F) → F) (p : Fin M → F) : F :=
  if s.multiply p then f (s.left p) * f (s.right p) else f (s.left p) + f (s.right p)
