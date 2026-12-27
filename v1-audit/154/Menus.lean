import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace PriceMenus

/-- Mixed prices in {1,2} fix the homogeneous scale exactly. -/
theorem scale (t z₁ z₂ : ℝ) (lo : 0 ≤ z₁) (hi : z₂ ≤ t)
    (one : t + z₁ = 1) (two : t + z₂ = 2) : t = 1 := by
  linarith

/-- At a tested endpoint the AND relaxation forces the Boolean value. -/
theorem andGate (a b w : ℝ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (lo : 0 ≤ w) (x : w ≤ a) (y : w ≤ b) (z : a+b-1 ≤ w) :
    w = a*b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith

/-- Compare the sum of two menu prices to a single near optimum.
    T = total mass, p = price at the chosen point, X = mass on a subset,
    k = number of matching edges there. -/
theorem excess (T p X k m Γ η δ : ℝ)
    (near : p ≤ m+η+δ) (mass : T ≤ m+Γ)
    (test : 3*m-k-2*η ≤ p-X+2*T) : X-k ≤ 3*η+2*Γ+δ := by
  linarith

/-- The additional half of the odd cut in the {1,2,3} menu. -/
theorem triples (T f z u v m t η δ : ℝ)
    (price : m+t-η ≤ T+z+2*f)
    (budget : u+2*f+(T-m) ≤ 3*(2*η+δ))
    (pos : 0 ≤ v) : t-7*η-3*δ ≤ z-u+v := by
  linarith

theorem pairs (T f z u v m t Γ η δ : ℝ)
    (price : m+t/2-η ≤ T+z+f)
    (budget : u+f+(T-m) ≤ 3*η+3*Γ+δ)
    (pos : 0 ≤ v) : t/2-4*η-3*Γ-δ ≤ z-u+v := by
  linarith
end PriceMenus

#print axioms PriceMenus.scale
#print axioms PriceMenus.andGate
#print axioms PriceMenus.excess
#print axioms PriceMenus.triples
#print axioms PriceMenus.pairs
