import ThreeQueryLCC.Correctors.Multilinear

namespace Audit205
open ThreeQueryLCC.Correctors
open Finset
noncomputable section

abbrev path : Fin 3 → Bool × Bool := fun _ => (false, false)

def wt (v : Bool × Bool) (π : Fin 3 → Bool × Bool) : ℝ :=
  if v.2 = false then (if π = path then 3/4 else 0) else 0

private theorem mass {Y : Fin 3 → Bool × Bool → ℝ} {y : Fin 3 → ℝ}
    (hy : ∀ k, SizeLE (Y k) (y k)) (i : Bool) :
    ∑ a, ∑ π, wt (i,a) π * ∏ k, |Y k (π k)| ≤ ∏ k, y k := by
  classical
  have aux : ∏ k, |Y k (path k)| ≤ ∏ k, y k :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => (hy k).abs_le _)
  have nn : 0 ≤ ∏ k, |Y k (path k)| := prod_nonneg (fun _ _ => abs_nonneg _)
  simpa [wt,ite_mul, Fintype.sum_bool] using
    (show (3:ℝ)/4 * ∏ k, |Y k (path k)| ≤ ∏ k, y k by linarith)

def T : SmoothMap 3 (1/2) Bool Bool where
  weight := wt
  nonneg := by intro v π; unfold wt; split_ifs <;> norm_num
  total := fun h i => mass h i
  smooth := by
    intro Y y hy h p hp i
    simpa [Fintype.card_bool] using mass hy i

theorem strict :
    T.Corrects (1/4) (fun _ => false) ∧
    indicator (fun _ : Bool => false) - (1-(1/4:ℝ))⁻¹ •
      (T.eval fun _ => indicator fun _ => false) = 0 ∧
    (0:ℝ) < (1-1/4)⁻¹*(1/4) := by
  classical
  refine ⟨?_, ?_, by norm_num⟩
  · intro i
    norm_num [SmoothMap.eval,T,wt,ite_mul,indicator,path]
  · ext v
    rcases v with ⟨i,b⟩
    cases b <;> norm_num [SmoothMap.eval,T,wt,ite_mul,indicator,path]

end
end Audit205
#print axioms Audit205.strict
