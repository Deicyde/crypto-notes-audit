import Std
namespace Bias143

/-- Rational frequencies in units of 1/D. All disagreements in these
    inequalities are measured after multiplication by D squared. -/
theorem cost_identity (D q p inside outside : Int) :
    outside*D + inside*(D-q) + (p-inside)*q =
    p*q + outside*D + (D-2*q)*inside := by grind

theorem optimum {D q p a b obs σ : Int} (d : 0 ≤ D) (small : 2*q ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (concentrated : b*D+a*(D-q)+(p-a)*q ≤ obs + σ*D) :
    p*q ≤ obs + σ*D := by
  rw [cost_identity] at concentrated
  have := Int.mul_nonneg hb d
  have := Int.mul_nonneg (show 0 ≤ D-2*q by omega) ha
  omega

theorem zero {D q p obs σ : Int}
    (concentrated : obs ≤ 0*D+0*(D-q)+(p-0)*q + σ*D) :
    obs ≤ p*q + σ*D := by simpa using concentrated

/-- A lower bound on the mass of small cells, even if the competing
    decomposition has fractional weights and different summands. -/
theorem excess {D q p b err τ σ : Int}
    (good : (q-τ)*(D-b) ≤ err) (total : err ≤ q*(D-p) + σ*D) :
    q*(p-b) ≤ τ*(D-b) + σ*D := by
  have balance : q*(p-b) - (τ*(D-b)+σ*D) =
      (q-τ)*(D-b) - (q*(D-p)+σ*D) := by grind
  omega

theorem required {D q p b err τ σ s : Int} (d : 0 < D)
    (nonneg : 0 ≤ b) (low : s ≤ q) (t : 0 ≤ τ) (pos : 0 < s)
    (tiny : τ * D ≤ s*s) (noise : σ ≤ τ)
    (good : (q-τ)*(D-b) ≤ err) (total : err ≤ q*(D-p) + σ*D) :
    p ≤ b+2*s := by
  have upper := excess good total
  have co := Int.mul_nonneg t nonneg
  have near := Int.mul_le_mul_of_nonneg_right noise (show 0 ≤ D by omega)
  rw [Int.mul_sub τ D b] at upper
  by_cases tight : p ≤ b+2*s
  · exact tight
  have one := Int.mul_le_mul_of_nonneg_right low (show 0 ≤ p-b by omega)
  have two := Int.mul_lt_mul_of_pos_left (show 2*s < p-b by omega) pos
  have c : s*(2*s) = 2*(s*s) := by grind
  omega

theorem outside {D p r s σ : Int} (hp : 0 ≤ p) (ss : 0 ≤ s) :
    (D-p)*(r+s)+σ*D ≤ (D-p)*r+(s+σ)*D := by
  have id : (D-p)*(r+s)+σ*D = (D-p)*r+(s+σ)*D-p*s := by grind
  have := Int.mul_nonneg hp ss
  omega

theorem tail_margin (k L : Nat) (hL : 8 ≤ L) :
    (L+4)*13200000000000*k ≤ 20000000000000*k*L := by
  have e := Nat.mul_le_mul_right k (show (L+4)*13200000000000 ≤ L*20000000000000 by omega)
  exact Nat.le_trans e (Nat.le_of_eq (by grind))

theorem switching {E L : Nat} (e : 20000*L ≤ E) (l : 1 ≤ L) :
    1+L+2 ≤ 899*E ∧ 1+L+1 ≤ E ∧ L+4 ≤ E := by omega

#print axioms cost_identity
#print axioms optimum
#print axioms zero
#print axioms excess
#print axioms required
#print axioms outside
#print axioms tail_margin
#print axioms switching
end Bias143
