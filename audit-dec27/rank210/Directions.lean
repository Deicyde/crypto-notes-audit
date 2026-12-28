import Std

namespace Directions
variable {G V : Type} [Add G] [Add V]

/-- Translation by h adds the fixed matrix U. -/
def acts (φ : G → V) (h : G) (U : V) := ∀ x, φ (x+h) = φ x + U

theorem no_zero_row (φ : G → V) (g0 : G) (m0 : V) (h : G)
    (left : g0 + h = h) (cancel : ∀ x y : V, x + y = y → x = m0)
    (zeroRow : acts φ h (φ h)) : φ g0 = m0 := by
  apply cancel _ (φ h)
  rw [← zeroRow, left]

theorem compose (φ : G → V) {h k : G} {U W : V}
    (assoc : ∀ x y z : G, (x+y)+z = x+(y+z))
    (assocV : ∀ x y z : V, (x+y)+z = x+(y+z))
    (a : acts φ h U) (b : acts φ k W) : acts φ (h+k) (U+W) := by
  intro x
  rw [← assoc, b, a, assocV]

theorem zero_row_add (φ : G → V) {h k : G}
    (assoc : ∀ x y z : G, (x+y)+z = x+(y+z))
    (assocV : ∀ x y z : V, (x+y)+z = x+(y+z))
    (a : acts φ h (φ h)) (b : acts φ k (φ k)) : acts φ (h+k) (φ (h+k)) := by
  rw [b h]
  exact compose φ assoc assocV a b

variable [Sub V]

theorem quotient_defect (φ : G → V) {h k : G} {U W : V}
    (assoc : ∀ x y z : G, (x+y)+z = x+(y+z))
    (assocV : ∀ x y z : V, (x+y)+z = x+(y+z))
    (swap : ∀ x y z t : G, x+y+(z+t) = x+z+(y+t))
    (swapV : ∀ x y z t : V, x+y+(z+t) = x+z+(y+t))
    (cancel : ∀ x y z : V, (x+z)-(y+z) = x-y)
    (a : acts φ h U) (b : acts φ k W) (x y : G) :
    φ (x+h) + φ (y+k) - φ ((x+h)+(y+k)) = φ x + φ y - φ (x+y) := by
  rw [a x, b y, swap, compose φ assoc assocV a b, swapV, cancel]

/-- On a coset, the error of the new linear map equals the old error at
    the chosen representative. In the application d = c + T(c). -/
theorem representative (φ L : G → V) {h : G} {U : V}
    (cancel : ∀ x y z : V, (x+z)-(y+z) = x-y)
    (a : acts φ h U) (d : G) : φ (d+h) - (L d + U) = φ d - L d := by
  rw [a, cancel]

#print axioms no_zero_row
#print axioms compose
#print axioms zero_row_add
#print axioms quotient_defect
#print axioms representative
end Directions
