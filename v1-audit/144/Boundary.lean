import Std

/-! Independent logic checks for Note 144.
The affine-space dimension arguments and the general circuit proof are in README.md. -/
namespace Boundary144

-- Enlarging a flat by its translate preserves a constant derivative.
theorem enlarge {X : Type} (f : X → Bool) (step : X → X) (F : X → Prop)
    (twice : ∀ x, step (step x) = x) (b : Bool)
    (h : ∀ x, F x → (f x ^^ f (step x)) = b) :
    ∀ x, F x ∨ F (step x) → (f x ^^ f (step x)) = b := by
  intro x hx
  rcases hx with hx | hx
  · exact h x hx
  · have other := h _ hx
    rw [twice] at other
    rwa [Bool.xor_comm]

-- Keep both points. The product is affine on the chosen equation.
theorem restrict_product :
    ∀ a b : Bool, (a = false ∨ b = false ∨ (a ^^ b) = false) ∧
    ∀ u v : Bool, (u ^^ v) = false → (u && v) = u := by decide

-- If the difference of the two products is independent of both fresh
-- variables, both shifts vanish. The earlier terms are folded into c.
theorem fresh_pair :
    ∀ a b c : Bool,
      (∀ x y : Bool, (((x ^^ a) && (y ^^ b)) ^^ (x && y)) = c) →
      a = false ∧ b = false ∧ c = false := by decide

-- A flat obtained after eliminating the early gates is too large unless
-- the circuit meets the ceiling bound. No assumption A ≥ floor((n-1)/2).
theorem rounding (n k A r : Nat) (hk : k ≤ n)
    (dim : n ≤ r + (A - (n-1)/2)) (small : r < k) :
    (3*n+1)/2 ≤ A + k := by omega

-- At equality, even one collision after the longer cut would contradict
-- the dimension hypothesis, in both parities.
theorem no_collision (n k A r : Nat) (eq : A + k = (3*n+1)/2)
    (hk : k ≤ n) (dim : n ≤ r + (A - (n+1)/2)) (small : r < k) : False := by
  omega

#print axioms enlarge
#print axioms restrict_product
#print axioms fresh_pair
#print axioms rounding
#print axioms no_collision

end Boundary144
