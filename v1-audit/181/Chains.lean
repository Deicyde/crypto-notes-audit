import Mathlib.Tactic.Ring
/- An upper unitriangular matrix of order three is recorded by its
   12, 23 and 13 entries. All parameters in this file are integers. -/
namespace ArrowAudit

abbrev Triple := ℤ × ℤ × ℤ
def mul (r s : Triple) : Triple :=
  (r.1+s.1, r.2.1+s.2.1, r.2.2 + s.2.2 + r.1*s.2.1)
def inv (r : Triple) : Triple := (-r.1,-r.2.1,r.1*r.2.1-r.2.2)

theorem step (a b d x y : ℤ) :
    let R : Triple := (x,y,0)
    let S : Triple := (a-x,b-y,d-x*(b-y))
    mul R S = (a,b,d) ∧ mul S R = (a,b,d+a*y-b*x) := by
  simp only [mul, Prod.mk.injEq]
  constructor <;> refine ⟨?_, ?_, ?_⟩ <;> ring

theorem signed (a b d x y : ℤ) :
    let A : Triple := (a,b,d)
    let B : Triple := (a,b,d+a*y-b*x)
    let R : Triple := (x,y,0)
    let S := mul (inv R) A
    mul A R = mul R B ∧ mul S A = mul B S ∧ mul R S = A ∧ mul S R = B := by
  simp only [mul, inv, Prod.mk.injEq]
  repeat' first | constructor | ring

-- Totals of the displacements of the two types of single transition.
theorem gap (a b r alpha beta k : ℤ) (h : k = b*alpha-a*beta) :
    k = a*(b*r-beta)-b*(a*r-alpha) := by
  rw [h]; ring

-- At (a,b,k)=(2,3,11) the word count permits radius one. Integral
-- displacements force a larger radius and rule out every lag below three.
theorem eleven (x y : ℤ) (hx : 0 ≤ x) (eq : 2*y-3*x = 11) : 7 ≤ y := by omega

-- At (2,3,1) a single elementary step at d = 0 or even a lag-one
-- nonnegative pair would need to meet the corner inequality.
theorem one (x y : ℤ) (hx : 0 ≤ x) (hy : y ≤ 3) (eq : 2*y-3*x = 1) :
    0 < x*(3-y) := by
  have h : x = 1 ∧ y = 2 := by omega
  rw [h.1, h.2]; decide

#print axioms step
#print axioms signed
#print axioms gap
#print axioms eleven
#print axioms one
end ArrowAudit
