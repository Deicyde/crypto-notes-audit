import Selectors

/- The rows and columns are (bit, lane). False is bit 0. All indices in
   the selected submatrix are bounded below. This file checks the odd-cut
   bound conditional on a factorization through the states at that cut. -/
namespace Pending

abbrev Point := Bool × Nat

def hit (h : Nat) (r c : Point) : Prop :=
  match r.1, c.1 with
  | false, false => (r.2 = 0 ∧ c.2 = 1) ∨ (r.2 = 1 ∧ c.2 = 0) ∨
                      (2 ≤ r.2 ∧ c.2 = r.2)
  | false, true => c.2 = r.2 + 1 ∨ (r.2 + 1 = h ∧ c.2 = 0)
  | true, false => c.2 = r.2 ∨ (r.2 = 0 ∧ c.2 = 1)
  | true, true => c.2 = r.2 ∧ r.2 ≠ 0

def row (i : Nat) : Point :=
  if i % 2 = 0 then (false, i/2)
  else if i = 1 then (true, 0) else (true, (i+1)/2)

def col (j : Nat) : Point :=
  if j = 0 then (true, 1) else if j = 1 then (false, 1)
  else if j = 2 then (false, 0) else if j % 2 = 0 then (false, j/2)
  else (true, (j+1)/2)

theorem bounded {h i : Nat} (hh : 2 ≤ h) (hi : i < 2*h-1) :
    (row i).2 < h ∧ (col i).2 < h := by
  constructor
  · unfold row
    split <;> (try split) <;> dsimp <;> omega
  · unfold col
    repeat' first | split | (dsimp; omega)

theorem path {h i j : Nat} (hh : 2 ≤ h) (_hi : i < 2*h-1) (_hj : j < 2*h-1) :
    hit h (row i) (col j) ↔ j = i ∨ j = i+1 := by
  unfold row col
  repeat' split
  all_goals simp [hit] <;> omega

theorem duplicate {h : Nat} (hh : 2 ≤ h) (c : Point) :
    hit h (false, 0) c ↔ hit h (true, 1) c := by
  rcases c with ⟨b,k⟩
  cases b <;> simp [hit] <;> omega

theorem pending_bound {h s : Nat} (hh : 2 ≤ h)
    (left : Point → Fin s → Prop) (right : Fin s → Point → Prop)
    (factor : ∀ r c, r.2 < h → c.2 < h →
      (hit h r c ↔ ∃ q, left r q ∧ right q c)) :
    2*h-1 ≤ s := by
  have diagonal (i : Fin (2*h-1)) :
      ∃ q, left (row i.val) q ∧ right q (col i.val) :=
    (factor _ _ (bounded hh i.isLt).1 (bounded hh i.isLt).2).mp
      ((path hh i.isLt i.isLt).mpr (.inl rfl))
  let f (i : Fin (2*h-1)) := Classical.choose (diagonal i)
  have spec (i : Fin (2*h-1)) :
      left (row i.val) (f i) ∧ right (f i) (col i.val) :=
    Classical.choose_spec (diagonal i)
  have cross (i j : Fin (2*h-1)) (eq : f i = f j) : i.val ≤ j.val := by
    have a := (spec i).1
    rw [eq] at a
    have edge := (factor _ _ (bounded hh i.isLt).1 (bounded hh j.isLt).2).mpr
      ⟨f j, a, (spec j).2⟩
    have := (path hh i.isLt j.isLt).mp edge
    omega
  exact SelectorAudit.size_le f (fun i j eq =>
    Fin.ext (Nat.le_antisymm (cross i j eq) (cross j i eq.symm)))

#print axioms path
#print axioms duplicate
#print axioms pending_bound
end Pending
