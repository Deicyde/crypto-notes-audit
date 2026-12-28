import Base208

/-! Twenty-two forced values, ten free. A cubic completion exists as a
matrix-valued projection. No field admits a Boolean scalar completion. -/
namespace Rank208
open FourierGrowth

def row {R : Type} [Zero R] (o u v w y z a q d b c : R) : ℕ → R
  | 0 => u
  | 3 => v
  | 5 => w
  | 6 => y
  | 9 => z
  | 10 => a
  | 17 => q
  | 20 => d
  | 27 => b
  | 29 => c
  | 11 | 13 | 14 | 16 | 19 | 21 | 22 | 23 | 30 => o
  | _ => 0

variable {K : Type} [Field K]

theorem faces {u v w y z a q d b c : K} (h : test 5 4 (row 1 u v w y z a q d b c)) :
    2*u-1 = (2*b-1)+(2*c-1) ∧ 2*w-1 = (2*a-1)+(2*b-1) ∧ z+a+b+c = 2 := by
  norm_num [test,row] at h
  obtain ⟨l,r,s,t,p,m⟩ := h
  refine ⟨?_,?_,?_⟩
  · linear_combination l + r + s + t - 2*p + 3*m
  · linear_combination -l + r - s + t + m
  · linear_combination -t + p - m

theorem impossible {a b c : K} (ha : a^2=1) (hb : b^2=1) (hc : c^2=1)
    (hab : (a+b)^2=1) (hbc : (b+c)^2=1) (habc : (a+b+c)^2=1) : False := by
  have h : 2*a*c = 0 := by linear_combination habc - hab - hbc + hb
  have hz : (2:K) = 0 := by
    linear_combination a*c*h - 2*c^2*ha - 2*hc
  have hn : (1:K) = 0 := by linear_combination hab - ha - hb - a*b*hz
  exact one_ne_zero hn

theorem forbidden {u v w y z a q d b c : K} (h : test 5 4 (row 1 u v w y z a q d b c))
    (hu : (2*u-1)^2=1) (hw : (2*w-1)^2=1) (hz : (2*z-1)^2=1)
    (ha : (2*a-1)^2=1) (hb : (2*b-1)^2=1) (hc : (2*c-1)^2=1) : False := by
  obtain ⟨e,f,g⟩ := faces h
  rw [e] at hu
  rw [f] at hw
  apply impossible ha hb hc hw hu
  have t : 2*a-1+(2*b-1)+(2*c-1) = -(2*z-1) := by linear_combination 2*g
  rw [t,neg_sq,hz]

/-- At the ten free places put I plus a signed interval sum of four
operators. On the other 22 points this table has only 0 or 2I. -/
def twice {R : Type} [AddCommGroup R] (o a b c d : R) :=
  row (o+o) (o+(b+c)) (o+(c+d)) (o+(a+b)) (o-(a+b+c+d))
    (o-(a+b+c)) (o+a) (o-(b+c+d)) (o+d) (o+b) (o+c)

theorem passes {R : Type} [AddCommGroup R] (o a b c d : R) :
    test 5 4 (twice o a b c d) := by
  norm_num [test,twice,row]
  repeat' first | constructor | abel

#print axioms faces
#print axioms impossible
#print axioms forbidden
#print axioms passes
end Rank208
