import Std

/- Geometry of the projected face. A three-bit vertex is its binary numeral.
   A walk is a list of internal vertices, without its source or sink. -/
namespace FaceCut

def target (x : Fin 8) : Nat := ((x.val / 4) + (x.val / 2 % 2)) % 2
def arc (x y : Fin 8) : Prop :=
  (x.val ≥ 4 ∧ y.val + 4 = x.val) ∨
  (x.val / 2 % 2 = 1 ∧ y.val + 2 = x.val) ∨
  (x.val % 2 ≠ target x ∧ y.val = x.val/2 * 2 + target x)

instance (x y : Fin 8) : Decidable (arc x y) := by unfold arc; infer_instance

def walk (x : Fin 8) : List (Fin 8) → Prop
  | [] => arc x 0
  | y :: ys => arc x y ∧ walk y ys

def hits (w : List (Fin 8)) : Prop := 1 ∈ w ∨ 6 ∈ w

theorem initial : ∀ x, arc 7 x → x = 6 ∨ x = 3 ∨ x = 5 := by decide
theorem next_step : ∀ x y : Fin 8, (x = 3 ∨ x = 5) → arc x y → y = 1 := by decide

theorem cut (w : List (Fin 8)) (hw : walk 7 w) : hits w := by
  match w with
  | [] => exact False.elim ((by decide : ¬ arc 7 0) hw)
  | x :: xs =>
    obtain ⟨h, rest⟩ := (show arc 7 x ∧ walk x xs from hw)
    rcases initial x h with hx | hx
    · exact Or.inr (List.mem_cons.mpr (Or.inl hx.symm))
    · match xs with
      | [] => exact False.elim ((by decide : (0 : Fin 8) ≠ 1) (next_step x 0 hx rest))
      | y :: ys =>
        have ey : y = 1 := next_step x y hx (show arc x y ∧ walk y ys from rest).1
        exact Or.inl (by simp [ey])

def apart (u v : List (Fin 8)) : Prop := ∀ i, i ∈ u → i ∈ v → False

theorem no_three (u v w : List (Fin 8)) (hu : walk 7 u) (hv : walk 7 v)
    (hw : walk 7 w) (a : apart u v) (b : apart u w) (c : apart v w) : False := by
  rcases cut u hu with u1 | u6 <;> rcases cut v hv with v1 | v6 <;>
    rcases cut w hw with w1 | w6 <;>
    first | exact a 1 u1 v1 | exact a 6 u6 v6 | exact b 1 u1 w1 |
      exact b 6 u6 w6 | exact c 1 v1 w1 | exact c 6 v6 w6

theorem two : walk 7 [3,1] ∧ walk 7 [6,2] ∧ apart [3,1] [6,2] := by
  simp only [walk, apart]
  decide

theorem obstruction (x : Fin 8) : ¬ arc 0 x ∧ ¬ arc x 7 := by
  exact (by decide : ∀ i, ¬ arc 0 i ∧ ¬ arc i 7) x

#print axioms cut
#print axioms no_three
#print axioms two
#print axioms obstruction
end FaceCut
