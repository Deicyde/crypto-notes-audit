import Mathlib.Algebra.Polynomial.Coeff

/- The obstruction only needs coefficients through order two on one line.
   The vectors here describe the three coordinates in the dot product. -/
namespace LiftCheck
abbrev V (K : Type) := K × K × K
variable {K : Type} [CommRing K] [Nontrivial K]
def dot (x y : V K) : K := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

theorem pairs (w : V K) : ∃ a b c d : V K,
    dot w c = 0 ∧ dot w d = 0 ∧ dot a c ≠ 0 ∧ dot b d ≠ 0 ∧
    dot a d = 0 ∧ dot b c = 0 := by
  obtain ⟨r,s,t⟩ := w
  by_cases hr : r = 0
  · by_cases hs : s = 0
    · exact ⟨(1,0,0),(0,1,0),(1,0,0),(0,1,0),by simp [dot,hr,hs]⟩
    · exact ⟨(1,0,0),(0,0,1),(1,0,0),(0,-t,s),by simp [dot,hr,hs,mul_comm t s]⟩
  · exact ⟨(0,1,0),(0,0,1),(-s,r,0),(-t,0,r),by simp [dot,hr,mul_comm s r,mul_comm t r]⟩

open Polynomial

def atCoeff (p : V K[X]) (i : ℕ) : V K := (p.1.coeff i, p.2.1.coeff i, p.2.2.coeff i)

omit [Nontrivial K] in
theorem coeff_two (p q : K[X]) (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) :
    (p*q).coeff 2 = p.coeff 1 * q.coeff 1 := by
  have hd : Finset.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  rw [coeff_mul, hd]
  simp [hp, hq]

/- The dot product cannot vanish in the polynomial ring, regardless of degree. -/
omit [Nontrivial K] in
theorem obstruction (p q : V K[X]) (hp : atCoeff p 0 = (0,0,0))
    (hq : atCoeff q 0 = (0,0,0)) (h : dot (atCoeff p 1) (atCoeff q 1) ≠ 0) :
    dot p q ≠ 0 := by
  simp only [atCoeff, Prod.mk.injEq] at hp hq
  intro eq
  have zero := congrArg (fun f : K[X] => f.coeff 2) eq
  simp only [dot, coeff_add, coeff_two _ _ hp.1 hq.1,
    coeff_two _ _ hp.2.1 hq.2.1, coeff_two _ _ hp.2.2 hq.2.2, coeff_zero] at zero
  exact h zero

theorem slack (Q : Nat) (hQ : 6273 < Q) :
    3 * 32 * (2*Q-1) < 193 * (Q-33) ∧ 192 * (Q-1) < 3 * 32 * (2*Q-1) := by
  omega
end LiftCheck
#print axioms LiftCheck.pairs
#print axioms LiftCheck.obstruction
#print axioms LiftCheck.slack
