import Std

namespace Overlap171

/-- For a field use F(s,b,x) = sx+b, I(s,x,y) = y-sx, delta(y,z) = y-z,
and step(s,x,z) = s(x-z). Only these laws are used. -/
structure Table (p : Nat) where
  F : Fin p → Fin p → Fin p → Fin p
  I : Fin p → Fin p → Fin p → Fin p
  delta : Fin p → Fin p → Fin p
  step : Fin p → Fin p → Fin p → Fin p
  intercept : ∀ s b x y, F s b x = y ↔ b = I s x y
  diff : ∀ s b x z, delta (F s b x) (F s b z) = step s x z
  cancel : ∀ s t x z, x ≠ z → step s x z = step t x z → s = t

abbrev Point (B k p : Nat) := Fin B × Fin k × Fin p
abbrev Line (B D p : Nat) := Fin B × Fin D × Fin p

variable {B k p D : Nat} (T : Table p) (width : k ≤ p) (slopes : D ≤ p)

def atCol (r : Line B D p) (x : Fin k) : Point B k p :=
  (r.1, x, T.F (Fin.castLE slopes r.2.1) r.2.2 (Fin.castLE width x))

/-- A row has no repeated variable. -/
theorem distinct_columns (r : Line B D p) (x y : Fin k)
    (eq : atCol T width slopes r x = atCol T width slopes r y) : x = y :=
  congrArg (fun z : Point B k p => z.2.1) eq

def through (v : Point B k p) (i : Fin D) : Line B D p :=
  (v.1, i, T.I (Fin.castLE slopes i) (Fin.castLE width v.2.1) v.2.2)

/-- The rows through each point are parametrized by all D slopes, exactly once. -/
theorem incidence (v : Point B k p) (r : Line B D p) :
    (∃ x, atCol T width slopes r x = v) ↔ r = through T width slopes v r.2.1 := by
  rcases r with ⟨b, s, a⟩
  rcases v with ⟨d, x, y⟩
  simp only [atCol, through, Prod.mk.injEq, T.intercept, true_and]
  constructor
  · rintro ⟨z, h, rfl, eq⟩
    exact ⟨h, eq⟩
  · rintro ⟨h, eq⟩
    exact ⟨x, h, rfl, eq⟩

theorem all_slopes (v : Point B k p) (i j : Fin D) :
    (∃ x, atCol T width slopes (through T width slopes v i) x = v) ∧
    (through T width slopes v i = through T width slopes v j → i = j) :=
  ⟨(incidence ..).2 rfl, fun eq => congrArg (fun r : Line B D p => r.2.1) eq⟩

/-- If rows meet twice, they are the same labelled row. This applies to
arbitrary choices of the column indices in the two rows. -/
theorem overlap (r s : Line B D p) (x y z w : Fin k) (two : x ≠ z)
    (first : atCol T width slopes r x = atCol T width slopes s y)
    (second : atCol T width slopes r z = atCol T width slopes s w) : r = s := by
  have xy : x = y := congrArg (fun v : Point B k p => v.2.1) first
  have zw : z = w := congrArg (fun v : Point B k p => v.2.1) second
  subst y w
  have hx := congrArg (fun v : Point B k p => v.2.2) first
  have hz := congrArg (fun v : Point B k p => v.2.2) second
  simp only [atCol] at hx hz
  have same : Fin.castLE slopes r.2.1 = Fin.castLE slopes s.2.1 := by
    apply T.cancel _ _ (Fin.castLE width x) (Fin.castLE width z)
    · exact fun h => two (Fin.ext (congrArg (fun i : Fin p => i.val) h))
    · rw [← T.diff _ r.2.2, ← T.diff _ s.2.2, hx, hz]
  have eq : r.2.1 = s.2.1 := Fin.ext (congrArg (fun i : Fin p => i.val) same)
  have hi := (incidence T width slopes (atCol T width slopes s x) r).1 ⟨x, first⟩
  have hj := (incidence T width slopes (atCol T width slopes s x) s).1 ⟨x, rfl⟩
  rw [eq] at hi
  exact hi.trans hj.symm

#print axioms distinct_columns
#print axioms incidence
#print axioms all_slopes
#print axioms overlap

end Overlap171
