import Mathlib.Tactic.Ring

namespace ClassCheck
variable {R : Type} [CommRing R]

/-- The common vertex equation depends on both labels through just one edge.
    All other contributions depend on at most one of the two labels. -/
theorem rectangle (F : R → R → R) (A B : R → R) (c : R)
    (law : ∀ x y, F x y + A x + B y = c) (x x' y y' : R) :
    F x y - F x' y - F x y' + F x' y' = 0 := by
  have value (u v : R) : F u v = c - B v - A u := by
    rw [← law u v]; ring
  rw [value x y,value x' y,value x y',value x' y']
  ring

/-- Translating a shear by the first basis vector and then undoing the
    shear gives a nonconstant vertical shift. This doesn't commute with
    translation by the second basis vector. -/
abbrev Point (R : Type) := R × R × R
def tx (v : Point R) : Point R := (v.1+1,v.2)
def ty (v : Point R) : Point R := (v.1,v.2.1+1,v.2.2)
def sx (v : Point R) : Point R := (v.1,v.2.1,v.2.2+v.1*v.2.1)
def mid (v : Point R) : Point R := (v.1,v.2.1,v.2.2+v.2.1)

theorem first (v : Point R) : sx (tx v) = mid (tx (sx v)) := by
  simp only [sx,tx,mid,Prod.mk.injEq]
  exact ⟨True.intro,True.intro,by ring⟩

theorem second [Nontrivial R] (v : Point R) : mid (ty v) ≠ ty (mid v) := by
  intro bad
  have eq : v.2.2 + (v.2.1 + 1) = v.2.2 + v.2.1 := congrArg (fun z => z.2.2) bad
  have h : (1 : R) = 0 := add_left_cancel (show v.2.1 + 1 = v.2.1 + 0 from
    (add_left_cancel eq).trans (add_zero _).symm)
  exact one_ne_zero h

/-- At an odd prime, the square shift and translations already violate
    centrality of commutators on a single face coordinate. -/
def sq (v : Point R) : Point R := (v.1,v.2.1,v.2.2+v.1^2)
def oddMid (v : Point R) : Point R := (v.1,v.2.1,v.2.2+2*v.1-1)

theorem oddFirst (v : Point R) : sq (tx v) = oddMid (tx (sq v)) := by
  simp only [sq,tx,oddMid,Prod.mk.injEq]
  exact ⟨True.intro,True.intro,by ring⟩

theorem oddSecond (h : (2 : R) ≠ 0) (v : Point R) :
    oddMid (tx v) ≠ tx (oddMid v) := by
  intro bad
  have eq : v.2.2 + 2 * (v.1 + 1) - 1 = v.2.2 + 2 * v.1 - 1 :=
    congrArg (fun z => z.2.2) bad
  apply h
  calc
    (2 : R) = (v.2.2 + 2 * (v.1 + 1) - 1) - (v.2.2 + 2 * v.1 - 1) := by ring
    _ = 0 := by rw [eq, sub_self]

#print axioms rectangle
#print axioms first
#print axioms second
#print axioms oddFirst
#print axioms oddSecond
end ClassCheck
