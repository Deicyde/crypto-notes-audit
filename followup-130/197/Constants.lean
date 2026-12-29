import Std

/- Standalone transport of the integer constants and a coarse bracketing
of the first power-of-two length. No upstream declaration is imported. -/
namespace Audit197

abbrev c₀ : Nat := 100000
abbrev c₁ : Nat := 45
abbrev c₂ : Nat := 7 * c₁ * (2 * c₀ + 3)
abbrev C₂ : Nat := 24 * (32 * (7 * c₁ * c₀)) + 6
abbrev c₃ : Nat := c₂ * 8
abbrev a : Nat := c₃ + 2
abbrev C : Nat := max 1 C₂ * (2 * a)

theorem constants :
    C = 24385901885856090744 ∧ 2 * a = 1008015124 ∧
    max C (2 * (2 * a)) = C := by decide +kernel

theorem brackets :
    2 ^ 135 < C ^ 2 * 135 ∧ C ^ 2 * 136 < 2 ^ 136 := by decide +kernel

theorem fractions :
    4 ^ 100 * 2 ^ 31 < 5 ^ 100 ∧ 16 ^ 10 < 2 ^ 3 * 13 ^ 10 := by decide +kernel

end Audit197

#print axioms Audit197.constants
#print axioms Audit197.brackets
#print axioms Audit197.fractions
