import Std

/-! When a label loses one vertex, a common descending path to a minimum
away from the loss is enough. Rank counts the number of lower values. -/
namespace Detour219
variable {V : Type} {E : V → V → Prop} {F K : V → Prop}

inductive Route (E : V → V → Prop) (K : V → Prop) : V → V → Prop where
  | stop {x} : K x → Route E K x x
  | step {x y} : K x → K y → E x y → Route E K x y
  | join {x y z} : Route E K x y → Route E K y z → Route E K x z

theorem reverse {x y : V} (symm : ∀ a b, E a b → E b a) (p : Route E K x y) :
    Route E K y x := by
  induction p with
  | stop k => exact .stop k
  | step u v e => exact .step v u (symm _ _ e)
  | join _ _ a b => exact .join b a

/-- K consists of precisely the points of the face F other than z.
The extremal rank of z prevents any descending step from entering z. -/
theorem descend (rank : V → Nat) (z m : V)
    (erase : ∀ x, K x ↔ F x ∧ x ≠ z) (peak : ∀ x, F x → rank x ≤ rank z)
    (improve : ∀ x, F x → x ≠ m → ∃ y, E x y ∧ F y ∧ rank y < rank x)
    (x : V) (hx : K x) : Route E K x m := by
  have walk (n : Nat) (a : V) (inK : K a) (bound : rank a ≤ n) : Route E K a m := by
    induction n generalizing a with
    | zero =>
      by_cases eq : a = m
      · exact eq ▸ Route.stop inK
      obtain ⟨_, _, _, lt⟩ := improve a ((erase a).mp inK).1 eq
      omega
    | succ n ih =>
      by_cases eq : a = m
      · exact eq ▸ Route.stop inK
      have fa := ((erase a).mp inK).1
      obtain ⟨b,e,fb,lt⟩ := improve a fa eq
      have kept : K b := by
        apply (erase b).mpr
        refine ⟨fb, ?_⟩
        intro eq
        rw [eq] at lt
        exact Nat.not_lt_of_le (peak _ fa) lt
      exact .join (.step inK kept e) (ih b kept (by omega))
  exact walk _ _ hx (Nat.le_refl _)

theorem avoid (rank : V → Nat) (z m : V) (symm : ∀ a b, E a b → E b a)
    (erase : ∀ x, K x ↔ F x ∧ x ≠ z) (peak : ∀ x, F x → rank x ≤ rank z)
    (improve : ∀ x, F x → x ≠ m → ∃ y, E x y ∧ F y ∧ rank y < rank x)
    (x y : V) (hx : K x) (hy : K y) : Route E K x y :=
  .join (descend rank z m erase peak improve x hx)
    (reverse symm (descend rank z m erase peak improve y hy))

#print axioms descend
#print axioms avoid
end Detour219
