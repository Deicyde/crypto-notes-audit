import Std

/- The same comparisons for distances measured in integral units of 1 / scale.
   The two implications are checked without assumptions about a proof system. -/
namespace Audit133

theorem disjoint (distance near far : Int) (h : near < far) :
    ¬(far ≤ distance ∧ distance ≤ near) := by omega

theorem outside (distance near far scale : Int) (lo : 0 ≤ distance) (hi : distance ≤ scale) :
    (scale < far → ¬far ≤ distance) ∧ (near < 0 → ¬distance ≤ near) := by omega

theorem endpoints (scale : Int) (hs : 0 < scale) :
    ∃ a b : Int, 0 ≤ a ∧ a ≤ scale ∧ 0 ≤ b ∧ b ≤ scale ∧
      scale ≤ a ∧ ¬a ≤ 0 ∧ b ≤ 0 ∧ ¬scale ≤ b := by
  exact ⟨scale, 0, by omega⟩

#print axioms disjoint
#print axioms outside
#print axioms endpoints
end Audit133
