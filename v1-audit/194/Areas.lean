import Std

/-!
For a derivation of one extra relator in the other presentation,
c is the signed face count and n the unsigned count for each row.
In the first derivation the fifth relation must be used.
-/
namespace Filling
set_option autoImplicit false

def Count (c n : Int) : Prop := -n ≤ c ∧ c ≤ n

theorem cube (c₁ c₂ c₃ c₄ c₅ n₁ n₂ n₃ n₄ n₅ : Int)
    (a : c₁ - c₃ + c₄ + 2*c₅ = 0) (b : -c₁ + c₃ = 0)
    (u : c₂ + c₃ - 3*c₄ = 3) (v : -c₂ - 3*c₄ = 0)
    (h₁ : Count c₁ n₁) (h₂ : Count c₂ n₂) (h₃ : Count c₃ n₃)
    (h₄ : Count c₄ n₄) (h₅ : Count c₅ n₅) (even : 2 ∣ n₅ - c₅) (used : 0 < n₅) :
    8 ≤ n₁ + n₂ + n₃ + n₄ + n₅ ∧
    (n₁ + n₂ + n₃ + n₄ + n₅ = 8 →
      n₁ = 3 ∧ n₂ = 0 ∧ n₃ = 3 ∧ n₄ = 0 ∧ n₅ = 2 ∧ c₅ = 0) := by
  unfold Count at *
  have lower : c₅ = 0 → n₅ ≥ 2 := by omega
  clear even
  by_cases zero : c₅ = 0
  · have h : n₅ ≥ 2 := by omega
    omega
  · by_cases pos : 0 < c₅ <;> omega

theorem square (c₁ c₂ c₃ c₄ c₆ n₁ n₂ n₃ n₄ n₆ : Int)
    (a : c₁ - c₃ + c₄ = 2) (b : -c₁ + c₃ = 0)
    (u : c₂ + c₃ - 3*c₄ + 3*c₆ = 0) (v : -c₂ - 3*c₄ = 0)
    (h₁ : Count c₁ n₁) (h₂ : Count c₂ n₂) (h₃ : Count c₃ n₃)
    (h₄ : Count c₄ n₄) (h₆ : Count c₆ n₆) :
    12 ≤ n₁ + n₂ + n₃ + n₄ + n₆ ∧
    (n₁ + n₂ + n₃ + n₄ + n₆ = 12 →
      n₁ = 0 ∧ n₂ = 6 ∧ n₃ = 0 ∧ n₄ = 2 ∧ n₆ = 4 ∧ c₆ = 4) := by
  unfold Count at *
  omega

#print axioms cube
#print axioms square
end Filling
