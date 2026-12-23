import Std

/-!
The three declarations after 'variable' are verbatim from note 155,
lean/Nechiporuk/Definitions/Programs.lean, lines 49–60. The proof models an
arbitrary rule on a finite collection of literal tests. It does not import
Mathlib or rebuild the graph or program development.
-/
namespace InfiniteLabels

variable {ι : Type}

/-- A Boolean function, as the property of an input that the value is 1. -/
abbrev BooleanFunction (ι : Type) := (ι → Bool) → Prop

/-- A label is absent (`none`), or is the literal "`x i = b`" (`some (i, b)`). -/
abbrev Label (ι : Type) := Option (ι × Bool)

/-- The label is absent, or is true at `x`. -/
def Consistent (x : ι → Bool) : Label ι → Prop
  | none => True
  | some (i, b) => x i = b

def allZero : BooleanFunction Nat := fun x => ∀ i, x i = false

def zeroInput (_ : Nat) := false
def singleBit (i j : Nat) := decide (j = i)

def nextIndex : Label Nat → Nat
  | none => 0
  | some (i, _) => i + 1

def bound : List (Label Nat) → Nat
  | [] => 0
  | l :: ls => max (nextIndex l) (bound ls)

theorem bound_covers {ls : List (Label Nat)} {l : Label Nat} (h : l ∈ ls) :
    nextIndex l ≤ bound ls := by
  induction ls with
  | nil => contradiction
  | cons a ls ih =>
    rw [List.mem_cons] at h
    rw [bound]
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

-- Any finite type of labels can be listed. The postprocessing rule may be
-- arbitrary. Only the bit labels can give it information about the input.
theorem misses_bit {Edge : Type} (edges : List Edge) (complete : ∀ e, e ∈ edges)
    (label : Edge → Label Nat) :
    ∃ i : Nat, (fun e => Consistent zeroInput (label e)) =
      (fun e => Consistent (singleBit i) (label e)) ∧
      allZero zeroInput ∧ ¬ allZero (singleBit i) := by
  let i := bound (edges.map label)
  refine ⟨i, ?_, fun _ => rfl, ?_⟩
  · funext e
    have le : nextIndex (label e) ≤ i := bound_covers (List.mem_map.mpr ⟨e, complete e, rfl⟩)
    cases h : label e with
    | none => rfl
    | some p =>
      obtain ⟨j, b⟩ := p
      rw [h] at le
      have ne : j ≠ i := Nat.ne_of_lt le
      simp [Consistent, singleBit, zeroInput, ne]
  · intro h
    have := h i
    simp [singleBit] at this

theorem impossible {Edge : Type} (edges : List Edge) (complete : ∀ e, e ∈ edges)
    (label : Edge → Label Nat) (verdict : (Edge → Prop) → Prop) :
    ¬ ∀ x : Nat → Bool, verdict (fun e => Consistent x (label e)) ↔ allZero x := by
  intro correct
  obtain ⟨i, same, yes, no⟩ := misses_bit edges complete label
  have accepted := (correct zeroInput).mpr yes
  rw [same] at accepted
  exact no ((correct (singleBit i)).mp accepted)

#print axioms misses_bit
#print axioms impossible
#eval Lean.versionString
end InfiniteLabels
