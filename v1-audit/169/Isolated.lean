import Std

namespace Isolated

/-- Bitwise integration of a pair of impulses on a cycle. -/
def stepBits (p q c : Nat) : Bool := xor (decide (p < c)) (decide (q < c))

theorem difference {p q c n : Nat} (hp : p < n) (hq : q < n) (hc : c < n) :
    xor (stepBits p q c) (stepBits p q (if c+1 < n then c+1 else 0)) =
    xor (decide (p = c)) (decide (q = c)) := by
  have edge (z : Nat) : decide (z < c+1) = xor (decide (z < c)) (decide (z = c)) := by
    rcases Nat.lt_trichotomy z c with lt | eq | gt
    · simp [lt, Nat.lt_succ_of_lt lt, Nat.ne_of_lt lt]
    · simp [eq]
    · simp [Nat.not_lt_of_le (Nat.le_of_lt gt), Nat.not_lt_of_le gt, Nat.ne_of_gt gt]
  have shut : stepBits p q (if c+1 < n then c+1 else 0) = stepBits p q (c+1) := by
    split
    · rfl
    · have : c+1=n := by omega
      simp [this,stepBits,hp,hq]
  rw [shut]
  simp only [stepBits, edge p, edge q]
  generalize decide (p<c) = b
  generalize decide (p=c) = d
  generalize decide (q<c) = f
  generalize decide (q=c) = g
  cases b <;> cases d <;> cases f <;> cases g <;> rfl

/-- Every disjunct that fires on a single-failure assignment must
    point to its unique violated constraint. Two different assignments
    of this type cannot use the same disjunct. -/
theorem distinct {I X D : Type} (holds : I → X → Prop) (fires : D → X → Prop)
    (isolated : ∀ i, ∃ x, ∀ j, holds j x ↔ j ≠ i)
    (denial : ∀ d, ∃ j, ∀ x, holds j x → ¬ fires d x)
    (cover : ∀ x, ∃ d, fires d x) :
    ∃ f : I → D, ∀ i j, f i = f j → i = j := by
  let x (i : I) := Classical.choose (isolated i)
  have hx (i : I) := Classical.choose_spec (isolated i)
  let f (i : I) := Classical.choose (cover (x i))
  have hf (i : I) : fires (f i) (x i) := Classical.choose_spec (cover (x i))
  refine ⟨f, fun i j e => ?_⟩
  obtain ⟨k, hk⟩ := denial (f i)
  have ki : k = i := by
    apply Classical.byContradiction
    intro ne
    exact hk _ ((hx i k).2 ne) (hf i)
  have kj : k = j := by
    apply Classical.byContradiction
    intro ne
    exact hk _ ((hx j k).2 ne) (e.symm ▸ hf j)
  exact ki.symm.trans kj

#print axioms difference
#print axioms distinct
end Isolated
