import Std

/- Finding 61. E is the tuple of earlier coefficient blocks, A the low
   block of the penultimate polynomial. The other coefficients, evaluation
   point and last polynomial are held fixed. Each earlier block goes through
   an invertible substitution, and the low block through an invertible
   substitution followed by a translation depending on E. -/
namespace Blocks

variable {E A X Y : Type}

def record (jet : E → X) (shift : E → A → Y) (p : E × A) : X × Y :=
  (jet p.1, shift p.1 p.2)

def recover (unjet : X → E) (unshift : E → Y → A) (p : X × Y) : E × A :=
  (unjet p.1, unshift (unjet p.1) p.2)

theorem reversible (jet : E → X) (unjet : X → E)
    (shift : E → A → Y) (unshift : E → Y → A)
    (l₁ : Function.LeftInverse unjet jet) (r₁ : Function.LeftInverse jet unjet)
    (l₂ : ∀ e, Function.LeftInverse (unshift e) (shift e))
    (r₂ : ∀ e, Function.LeftInverse (shift e) (unshift e)) :
    Function.LeftInverse (recover unjet unshift) (record jet shift) ∧
    Function.LeftInverse (record jet shift) (recover unjet unshift) := by
  constructor
  · rintro ⟨e,a⟩
    simp only [recover, record, l₁ e, l₂ e a]
  · rintro ⟨x,y⟩
    simp only [record, recover, r₁ x, r₂ (unjet x) y]

-- The two adjacent powers 2i, 2i+1 of t₁ in a block distinguish its
-- two coefficients in that variable. Different blocks are disjoint.
theorem disjoint (i j a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (same : 2*i + a = 2*j + b) : i = j ∧ a = b := by omega

theorem block_fits (d i a : Nat) (hd : 3 ≤ d) (hi : i ≤ d-2) (ha : a ≤ 1) :
    2*i + a < 2 * (d^2 * 2^(d+5)) := by
  have h₁ : d ≤ d^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right d (by omega)
  have h₂ := Nat.le_mul_of_pos_right (d^2) (show 0 < 2^(d+5) from Nat.pow_pos (by decide))
  omega

#print axioms reversible
#print axioms disjoint
#print axioms block_fits
end Blocks
