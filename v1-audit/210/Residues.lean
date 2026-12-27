import Std
set_option autoImplicit false
namespace Residues
variable {X : Type} [Add X] [Zero X]

def d (a : X) (f : X → Int) (x : X) : Int := f (x + a) - f x

def Cubic (m : Int) (f : X → Int) : Prop :=
  ∀ a b c e x, d a (d b (d c (d e f))) x % m = 0

def remainder (p : Int) (f : X → Int) (x : X) := (f x - f 0) % p

/-- The single residual binary digit is additive for every integer lift. -/
theorem two (zero : ∀ a : X, 0 + a = a) (order : ∀ x a : X, x+a+a = x)
    {f : X → Int} (h : Cubic 8 f) (a b : X) :
    remainder 2 f (a+b) = (remainder 2 f a + remainder 2 f b) % 2 := by
  have eq := h a a b b 0
  unfold d at eq
  simp only [order] at eq
  simp only [zero] at eq
  unfold remainder
  omega

/-- Evaluate the third difference one step behind the origin. -/
theorem three (zero : ∀ a : X, 0 + a = a) (order : ∀ x a : X, x+a+a+a = x)
    {f : X → Int} (h : Cubic 9 f) (a b : X) :
    remainder 3 f (a+b) = (remainder 3 f a + remainder 3 f b) % 3 := by
  have eq := h a a a b (0+a+a)
  unfold d at eq
  simp only [order] at eq
  simp only [zero] at eq
  unfold remainder
  omega

def digit2 (x : Fin 2) : Int := x.val
def digit3 (x : Fin 3) : Int := x.val
theorem liftedTwo : Cubic 8 digit2 := by unfold Cubic; decide
theorem liftedThree : Cubic 9 digit3 := by unfold Cubic; decide

-- The distinct rotations used in the conversion have the right residues.
theorem shiftedTwo (x t : Int) :
    (x - t - (x-t)%2) % 2 = 0 := by omega
theorem shiftedThree (x t : Int) :
    (x - t - ((x-t+1)%3-1)) % 3 = 0 := by omega

#print axioms two
#print axioms three
#print axioms liftedTwo
#print axioms liftedThree
#print axioms shiftedTwo
#print axioms shiftedThree
end Residues
