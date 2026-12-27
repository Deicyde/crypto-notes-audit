import Init

/- Vertices of each horizontal face are indexed in counterclockwise order,
   starting at (0,0). A replacement may assign arbitrary nonzero signs. -/
namespace CubeReview
abbrev Face := Fin 4
abbrev Plane := Fin 5
abbrev Signs := Plane → Bool → Face → Bool

def f (i : Face) : Int :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | _ => -2

def original (g : Plane) (z : Bool) (i : Face) : Int :=
  if g.val = 4 then (if z then 1 else -1) else f (i + ⟨g.val % 4, by omega⟩)

def cuts (a b : Int) : Prop := a*b < 0
instance (a b : Int) : Decidable (cuts a b) := inferInstanceAs (Decidable (a*b < 0))

def n4 (f : Face → Nat) := f 0 + f 1 + f 2 + f 3
def n5 (f : Plane → Nat) := f 0 + f 1 + f 2 + f 3 + f 4

theorem originalOnce :
    (∀ z i, n5 (fun g => if cuts (original g z i) (original g z (i+1)) then 1 else 0) = 1) ∧
    (∀ i, n5 (fun g => if cuts (original g false i) (original g true i) then 1 else 0) = 1) ∧
    (∀ z i, n5 (fun g => if original g z i = 0 then 1 else 0) = 1) := by
  decide +kernel

def agree (s : Signs) : Prop :=
  (∀ g z i, cuts (original g z i) (original g z (i+1)) → s g z i ≠ s g z (i+1)) ∧
  (∀ g i, cuts (original g false i) (original g true i) → s g false i ≠ s g true i)

def change (a b : Bool) : Nat := if a = b then 0 else 1
def perimeter (u : Face → Bool) := n4 fun i => change (u i) (u (i+1))
def vertical (s : Signs) (g : Plane) := n4 fun i => change (s g false i) (s g true i)
def total (s : Signs) :=
  n5 fun g => perimeter (s g false) + perimeter (s g true) + vertical s g

theorem evenSquare (u : Face → Bool) (h : ∃ i, u i ≠ u (i+1)) : 2 ≤ perimeter u := by
  have sq : ∀ a b c d : Bool, (a ≠ b ∨ b ≠ c ∨ c ≠ d ∨ d ≠ a) →
      2 ≤ change a b + change b c + change c d + change d a := by decide +kernel
  apply sq (u 0) (u 1) (u 2) (u 3)
  obtain ⟨⟨i, hi⟩, ne⟩ := h
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact .inl ne
  · exact .inr (.inl ne)
  · exact .inr (.inr (.inl ne))
  · exact .inr (.inr (.inr ne))

theorem lower (s : Signs) (h : agree s) : 20 ≤ total s := by
  have someCut : ∀ g : Plane, g.val < 4 → ∀ z, ∃ i, cuts (original g z i) (original g z (i+1)) := by
    decide +kernel
  have face (g : Plane) (hg : g.val < 4) (z : Bool) : 2 ≤ perimeter (s g z) := by
    obtain ⟨i, hi⟩ := someCut g hg z
    exact evenSquare _ ⟨i, h.1 g z i hi⟩
  have two (g : Plane) (hg : g.val < 4) :
      4 ≤ perimeter (s g false) + perimeter (s g true) + vertical s g :=
    Nat.le_trans (Nat.add_le_add (face g hg false) (face g hg true)) (Nat.le_add_right ..)
  have v (i : Face) : change (s 4 false i) (s 4 true i) = 1 := by
    have ne := h.2 4 i (by change (-1:Int) * 1 < 0; decide)
    simp [change, ne]
  have last : vertical s 4 = 4 := by simp [vertical, n4, v]
  have endBound : 4 ≤ perimeter (s 4 false) + perimeter (s 4 true) + vertical s 4 := by
    rw [last]; exact Nat.le_add_left ..
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (two 0 (by decide)) (two 1 (by decide))) (two 2 (by decide))) (two 3 (by decide))) endBound

def shifted : Signs := fun g z i => decide (0 < 2 * original g z i + 1)
theorem attained : agree shifted ∧ total shifted = 20 := by
  unfold agree
  decide +kernel

#print axioms originalOnce
#print axioms lower
#print axioms attained
end CubeReview
