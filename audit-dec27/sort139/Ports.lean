import Std

namespace SortingAudit

/-- Allowed support after any diagonal toggle. The reciprocal equation on a
    long edge is part of the hypothesis. Padding can only use the diagonal. -/
def Allowed (mate : Nat → Nat) (last : Nat → Bool) (i j : Nat) : Prop :=
  j = i ∨
  (i % 3 = 0 ∧ j = i + 1) ∨
  (i % 3 = 1 ∧ ((last i = true ∧ j = i + 1) ∨
    (last i = false ∧ (j + 1 = i ∨ j = i + 2)))) ∨
  (i % 3 = 2 ∧ (j + 3 = i ∨ (j = 3 * mate (i / 3) + 1 ∧ i = 3 * mate (j / 3) + 2)))

theorem row_cover (mate : Nat → Nat) (last : Nat → Bool) (i : Nat) :
    ∃ p q r : Nat, ∀ j, Allowed mate last i j → j = p ∨ j = q ∨ j = r := by
  by_cases a : i % 3 = 0
  · refine ⟨i, i+1, i, ?_⟩
    intro j h
    unfold Allowed at h
    omega
  by_cases b : i % 3 = 1
  · cases he : last i with
    | false =>
      refine ⟨i, i-1, i+2, ?_⟩
      intro j h
      simp only [Allowed, he, Bool.false_eq_true, false_and, false_or] at h
      omega
    | true =>
      refine ⟨i, i+1, i, ?_⟩
      intro j h
      simp only [Allowed, he, Bool.true_eq_false, false_and, or_false] at h
      omega
  · refine ⟨i, i-3, 3 * mate (i/3) + 1, ?_⟩
    intro j h
    unfold Allowed at h
    omega

theorem column_cover (mate : Nat → Nat) (last : Nat → Bool) (j : Nat) :
    ∃ p q r : Nat, ∀ i, Allowed mate last i j → i = p ∨ i = q ∨ i = r := by
  by_cases a : j % 3 = 0
  · refine ⟨j, j+1, j-2, ?_⟩
    intro i h
    unfold Allowed at h
    omega
  by_cases b : j % 3 = 1
  · refine ⟨j, j-1, 3 * mate (j/3) + 2, ?_⟩
    intro i h
    unfold Allowed at h
    omega
  · refine ⟨j, j-1, j+3, ?_⟩
    intro i h
    unfold Allowed at h
    omega

def forward : List (Bool × Bool) → Bool → Bool
  | [], x => x
  | (z,t) :: ps, x => forward ps (x ^^ (t && (z && x)))

theorem forward_product (ps : List (Bool × Bool)) (x : Bool) :
    forward ps x = (x && ps.all (fun p => !(p.1 && p.2))) := by
  induction ps generalizing x with
  | nil => simp [forward]
  | cons p ps ih =>
    obtain ⟨z,t⟩ := p
    rw [forward, ih, List.all_cons]
    cases z <;> cases t <;> cases x <;> simp

def backward : List (Bool × Bool) → Bool → Bool
  | [], x => x
  | (r,v) :: ps, x => v ^^ (!r && backward ps x)

theorem backward_prefix (pre post : List (Bool × Bool)) (x : Bool) :
    backward (pre ++ post) x =
      (backward pre false ^^ (pre.all (fun p => !p.1) && backward post x)) := by
  induction pre with
  | nil => simp [backward]
  | cons p pre ih =>
    obtain ⟨r,v⟩ := p
    rw [List.cons_append, backward, ih, backward, List.all_cons]
    rw [Bool.and_xor_distrib_left, Bool.xor_assoc, Bool.and_assoc]

end SortingAudit

#print axioms SortingAudit.row_cover
#print axioms SortingAudit.column_cover
#print axioms SortingAudit.forward_product
#print axioms SortingAudit.backward_prefix
