import Std

/-! The rank calculation in the report gives consecutive levels joined
by matching pattern, and additional edges within levels. The latter may
be arbitrary in the following argument. -/
namespace Levels219

inductive Point where
  | north
  | apex
  | slice (height : Nat) (v : List Bool)

def place (p j : Nat) (v : List Bool) : Point :=
  if j = 0 then .north else if j = p+1 then .apex else .slice j v

def level (p : Nat) : Point → Nat
  | .north => 0
  | .apex => p+1
  | .slice j _ => j

theorem at_level (p j : Nat) (v : List Bool) : level p (place p j v) = j := by
  unfold place
  split
  · subst j; rfl
  · split
    · subst j; rfl
    · rfl

variable (p : Nat) (H : Point → Point → Prop)

inductive Step : Point → Point → Prop where
  | forward {j : Nat} {v : List Bool} : j < p+2 → v.length = p → Step (place p j v) (place p (j+1) v)
  | back {j : Nat} {v : List Bool} : j < p+2 → v.length = p → Step (place p (j+1) v) (place p j v)
  | same {a b} : (H a b ∨ H b a) → level p a = level p b → Step a b

inductive Walk : Point → Point → Nat → Prop where
  | stop (x) : Walk x x 0
  | more {x y z n} : Step p H x y → Walk y z n → Walk x z (n+1)

variable {p H}

theorem join {x y z n m} (a : Walk p H x y n) (b : Walk p H y z m) :
    Walk p H x z (n+m) := by
  induction a with
  | stop => simpa using b
  | more e _ ih => rw [Nat.succ_add]; exact .more e (ih b)

theorem backward {x y n} (a : Walk p H x y n) : Walk p H y x n := by
  induction a with
  | stop => exact .stop _
  | @more x z y n e _ ih =>
    have rev : Step p H z x := by
      cases e with
      | forward lt good => exact .back lt good
      | back lt good => exact .forward lt good
      | same h eq => exact .same h.symm eq.symm
    exact join ih (.more rev (.stop _))

theorem lower {x y n} (a : Walk p H x y n) : level p y ≤ level p x + n := by
  induction a with
  | stop => omega
  | @more x z y n e _ ih =>
    have inc : level p z ≤ level p x + 1 := by
      cases e with
      | forward | back => rw [at_level, at_level]; omega
      | same _ eq => omega
    omega

theorem along {v : List Bool} (hv : v.length = p) {i j : Nat} (le : i ≤ j) (hj : j ≤ p+2) :
    Walk p H (place p i v) (place p j v) (j-i) := by
  induction le with
  | refl => rw [Nat.sub_self]; exact .stop _
  | @step j le ih =>
    change i ≤ j at le
    rw [show j.succ-i = j-i+1 by omega]
    exact join (ih (by omega)) (.more (.forward hj hv) (.stop _))

theorem from_north {v : List Bool} (hv : v.length = p) {j : Nat} (hj : j ≤ p+2) :
    Walk p H .north (place p j v) j ∧
    ∀ n, Walk p H .north (place p j v) n → j ≤ n := by
  refine ⟨along hv (Nat.zero_le j) hj, ?_⟩
  intro n a
  have led := lower a
  rw [at_level] at led
  exact (Nat.zero_add n) ▸ (show j ≤ 0 + n from led)

theorem via_apex {v : List Bool} (hv : v.length = p) {j : Nat} (hj : j ≤ p+2) :
    Walk p H (place p j v) .apex (p+1-j+(j-(p+1))) := by
  have apex : place p (p+1) v = .apex := by simp [place]
  rw [← apex]
  rcases Nat.le_total j (p+1) with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]
    exact along hv h (by omega)
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add]
    exact backward (along hv h hj)

theorem diameter_upper {v w : List Bool} {i j : Nat}
    (hv : v.length = p) (hw : w.length = p) (hi : i ≤ p+2) (hj : j ≤ p+2) :
    ∃ n ≤ p+2, Walk p H (place p i v) (place p j w) n := by
  by_cases small : i+j ≤ p+2
  · exact ⟨i+j, small, join (backward (from_north hv hi).1) (from_north hw hj).1⟩
  · refine ⟨_, ?_, join (via_apex hv hi) (backward (via_apex hw hj))⟩
    omega

theorem only_apex (v : List Bool) (j : Nat) (hv : v.length = p) (hj : j ≤ p+2)
    (reach : Walk p H .north (place p j v) (p+1))
    (least : ∀ n, Walk p H .north (place p j v) n → p+1 ≤ n) :
    place p j v = .apex := by
  obtain ⟨a, b⟩ := from_north (H := H) hv hj
  have := Nat.le_antisymm (b _ reach) (least _ a)
  simp [this, place]

#print axioms lower
#print axioms from_north
#print axioms diameter_upper
#print axioms only_apex
end Levels219
