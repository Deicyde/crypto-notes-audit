import Std

namespace Audit220

/-- The four originals, the chosen spare e and their relevant coordinates. -/
structure Data where
  a : Int
  b : Int
  c : Int
  d : Int
  ab : Int
  ac : Int
  ad : Int
  bc : Int
  bd : Int
  cd : Int
  abc : Int
  abd : Int
  acd : Int
  bcd : Int
  abcd : Int
  e : Int
  ae : Int

namespace Data
variable (h : Data)

def zy := (h.a+h.b-h.ab) + 2*(h.ac+h.ad-h.a-h.acd) + (h.bc+h.bd-h.b-h.bcd)
    + (h.ad+h.cd-h.d-h.acd) + (h.ac+h.cd-h.c-h.acd) - (h.c+h.d-h.cd)

def K := (h.a+h.b-h.ab) + (h.ac+h.bc-h.c-h.abc) + (h.ad+h.bd-h.d-h.abd)
    + 3*(h.ad+h.cd-h.d-h.acd) + 3*(h.ac+h.cd-h.c-h.acd)
    + 2*(h.ac+h.ad-h.a-h.acd) + (h.bc+h.bd-h.b-h.bcd) + (h.abc+h.abd-h.ab-h.abcd)

def y := h.abcd - h.bcd
def t := h.ae - h.e
def s := h.ae - h.a

theorem cmi_identity : 2*h.zy + h.a = h.y + h.K := by
  unfold zy y K
  omega

theorem penalty_gap (delta : Int) :
    2*h.zy + h.e + delta = h.K + (delta - h.t + h.y + h.s) := by
  have c := cmi_identity h
  unfold t s
  omega

/-- u entries are the four remaining peers of a. v entries are those of e.
    Other is the sum of all remaining rows. -/
theorem two_rows (u1 u2 u3 u4 v1 v2 v3 v4 other : Int) :
    let delta := h.t + u1+u2+u3+u4 + h.s + v1+v2+v3+v4 + other
    4*h.zy + 2*h.e + 2*delta =
      2*h.K + 2*(h.y+u1) + (u2+u3) + (u3+u4) + (u4+u2)
      + 2*(h.s+v1) + 2*(h.s+v2) + 2*(v3+v4) + 2*other := by
  dsimp only
  have eq := h.penalty_gap (h.t + u1+u2+u3+u4 + h.s + v1+v2+v3+v4 + other)
  omega

theorem lower (delta : Int) (hk : 0 ≤ h.K) (hg : 0 ≤ delta - h.t + h.y + h.s)
    (hd : 0 ≤ delta) : -h.e ≤ 2*(h.zy + 100000*delta) := by
  have eq := h.penalty_gap delta
  omega

theorem equality (delta : Int) (hk : 0 ≤ h.K) (hg : 0 ≤ delta - h.t + h.y + h.s)
    (hd : 0 ≤ delta) (he : -h.e = 2*(h.zy + 100000*delta)) :
    delta = 0 ∧ h.K = 0 ∧ delta - h.t + h.y + h.s = 0 := by
  have eq := h.penalty_gap delta
  omega

theorem five (a b c d e : Int) :
    2*(a+b+c+d+e) = (a+b)+(b+c)+(c+d)+(d+e)+(e+a) := by omega

theorem seven (a b c d e f g : Int) :
    2*(a+b+c+d+e+f+g) = (a+b)+(b+c)+(c+d)+(d+e)+(e+f)+(f+g)+(g+a) := by omega

def demo : Data := ⟨2,2,2,2,4,3,3,3,3,3,4,4,4,4,4,2,2⟩

theorem tight : demo.zy = -1 ∧ demo.K = 0 ∧ demo.t = 0 ∧ demo.s = 0 ∧ demo.y = 0 ∧
    2*demo.zy = -demo.e := by decide +kernel

#print axioms cmi_identity
#print axioms penalty_gap
#print axioms two_rows
#print axioms lower
#print axioms equality
#print axioms five
#print axioms seven
#print axioms tight

end Data
end Audit220
