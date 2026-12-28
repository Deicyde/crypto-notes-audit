import Std

/- A signed joint table with two given sets of integer marginals.
   The common sum M may vanish. All weights can be scaled after construction. -/
namespace Binary141

variable {A B : Type} [DecidableEq A] [DecidableEq B]

def cell (L : A → Int) (R : B → Int) (M : Int) (a₀ : A) (b₀ : B) (a : A) (b : B) :=
  (if b = b₀ then L a else 0) + (if a = a₀ then R b else 0) -
    (if a = a₀ ∧ b = b₀ then M else 0)

theorem transpose (L : A → Int) (R : B → Int) (M : Int) (a₀ : A) (b₀ : B) (a : A) (b : B) :
    cell L R M a₀ b₀ a b = cell R L M b₀ a₀ b a := by
  simp only [cell, and_comm, Int.add_comm]

theorem zeroSum {U : Type} (xs : List U) : (xs.map (fun _ => (0 : Int))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_zero]

theorem row (L : A → Int) (R : B → Int) (M : Int) (a₀ : A) (b₀ : B) (a : A)
    (bs : List B) (outside : b₀ ∉ bs) (total : R b₀ + (bs.map R).sum = M) :
    ((b₀ :: bs).map (cell L R M a₀ b₀ a)).sum = L a := by
  rw [List.map_cons, List.sum_cons]
  by_cases eq : a = a₀
  · have other : bs.map (cell L R M a₀ b₀ a) = bs.map R := by
      apply List.map_congr_left
      intro b hb
      have ne : b ≠ b₀ := fun same => outside (same ▸ hb)
      simp [cell, eq, ne]
    rw [other]
    simp only [cell, eq, ite_true, and_self]
    omega
  · have other : bs.map (cell L R M a₀ b₀ a) = bs.map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro b hb
      have ne : b ≠ b₀ := fun same => outside (same ▸ hb)
      simp [cell, eq, ne]
    rw [other, zeroSum]
    simp [cell, eq]

theorem column (L : A → Int) (R : B → Int) (M : Int) (a₀ : A) (b₀ : B) (b : B)
    (xs : List A) (outside : a₀ ∉ xs) (total : L a₀ + (xs.map L).sum = M) :
    ((a₀ :: xs).map (fun a => cell L R M a₀ b₀ a b)).sum = R b := by
  have h : (fun a => cell L R M a₀ b₀ a b) = cell R L M b₀ a₀ b :=
    funext fun _ => transpose _ _ _ _ _ _ _
  rw [h]
  exact row _ _ _ _ _ _ _ outside total

theorem pinned (M : Int) (a₀ : A) (b₀ : B) (a : A) (b : B) :
    cell (fun x => if x = a₀ then M else 0) (fun y => if y = b₀ then M else 0) M a₀ b₀ a b =
      (if a = a₀ ∧ b = b₀ then M else 0) := by
  by_cases ea : a = a₀ <;> by_cases eb : b = b₀ <;> simp [cell, ea, eb]

#print axioms transpose
#print axioms zeroSum
#print axioms row
#print axioms column
#print axioms pinned
end Binary141
