import Std

/- A standalone specialization of note 207 to n = 3 and D = 4.
   The output of a polynomial over the two-element field is represented by Bool.
   Equal residues forcing equal outputs is the condition used in CountsModulo. -/
namespace CountBits

abbrev Input := Bool × Bool × Bool
def residue (x : Input) := (x.1.toNat + x.2.1.toNat + x.2.2.toNat) % 4
def viaResidue (f : Input → Bool) := ∀ x y, residue x = residue y → f x = f y

theorem constantCounts : viaResidue (fun _ => false) := by
  intro x y _
  rfl

-- No Boolean function, regardless of degree, can supply a decoder with all four values.
theorem noDecoder (f : Input → Bool) (g : Bool → Nat) :
    ¬ ∀ x, g (f x) = residue x := by
  intro h
  have a := h (false, false, false)
  have b := h (true, false, false)
  have c := h (true, true, false)
  change g (f _) = 0 at a
  change g (f _) = 1 at b
  change g (f _) = 2 at c
  cases ha : f (false, false, false) <;>
    cases hb : f (true, false, false) <;>
    cases hc : f (true, true, false) <;>
    simp only [ha, hb, hc] at a b c <;> omega

-- The degree-one and degree-two symmetric polynomials over the two-element field.
def low (x : Input) := x.1 ^^ x.2.1 ^^ x.2.2
def high (x : Input) :=
  (x.1 && x.2.1) ^^ (x.1 && x.2.2) ^^ (x.2.1 && x.2.2)

theorem twoBits (x : Input) :
    (low x).toNat + 2 * (high x).toNat = residue x := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

#print axioms constantCounts
#print axioms noDecoder
#print axioms twoBits
#eval Lean.versionString
end CountBits
