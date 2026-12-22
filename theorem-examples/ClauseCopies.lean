import Std

/- Standalone check of the multiplicity issue in note 173. No Mathlib imports.
   The list aliases and size reproduce Shared/ProofSystems/CNF.lean.
   ThreeCNF is parameterized by finite types below in the examples. Its two
   unused Mathlib finiteness instance fields are omitted in this model.
   The clauses of Renamed and Lists are those in Formulas/ThreeCNF.lean:44–47
   and Numbering/Listing.lean:18–27. Neither predicate counts occurrences.
   This file does not check the generator or reprove the separation theorem. -/

abbrev Literal (V : Type) := V × Bool
abbrev Clause (V : Type) := List (Literal V)
abbrev CNF (V : Type) := List (Clause V)
def CNF.size {V : Type} (Φ : CNF V) : Nat := (Φ.map List.length).sum

structure ThreeCNF where
  Var : Type
  Clause : Type
  lit : Clause → Fin 3 → Literal Var

def ThreeCNF.clause (τ : ThreeCNF) (c : τ.Clause) : _root_.Clause τ.Var :=
  [τ.lit c 0, τ.lit c 1, τ.lit c 2]

structure ThreeCNF.Renamed {W : Type} (τ : ThreeCNF) (name : τ.Var → W) (Φ : CNF W) : Prop where
  injective : Function.Injective name
  mem_iff : ∀ C, C ∈ Φ ↔ ∃ c, (τ.clause c).map (fun l => (name l.1, l.2)) = C

abbrev Listing (α : Type) := List α × List (α × Clause α)
variable {α : Type} {τ : ThreeCNF} {name : τ.Var → α} {label : τ.Clause → α}

def entry (name : τ.Var → α) (label : τ.Clause → α) (c : τ.Clause) : α × Clause α :=
  (label c, (τ.clause c).map fun l => (name l.1, l.2))

structure Lists (L : Listing α) (τ : ThreeCNF) (name : τ.Var → α) (label : τ.Clause → α) : Prop where
  name_injective : Function.Injective name
  label_injective : Function.Injective label
  vars : ∀ x, x ∈ L.1 ↔ ∃ v, name v = x
  clauses : ∀ x, x ∈ L.2 ↔ ∃ c, entry name label c = x

def copies (r : Nat) (xs : List α) := (List.replicate r xs).flatten

theorem mem_copies (r : Nat) (xs : List α) (x : α) :
    x ∈ copies (r+1) xs ↔ x ∈ xs := by
  simp [copies, List.mem_flatten, List.mem_replicate]

theorem renamed_copies {Φ : CNF α} (h : τ.Renamed name Φ) (r : Nat) :
    τ.Renamed name (copies (r+1) Φ) :=
  ⟨h.injective, fun C => (mem_copies r Φ C).trans (h.mem_iff C)⟩

theorem listing_copies {L : Listing α} (h : Lists L τ name label) (r : Nat) :
    Lists (L.1, copies (r+1) L.2) τ name label :=
  ⟨h.name_injective, h.label_injective, h.vars, fun x => (mem_copies r L.2 x).trans (h.clauses x)⟩

theorem exact_size (Φ : CNF α) (r : Nat) :
    CNF.size (copies r Φ) = r * CNF.size Φ := by
  induction r with
  | zero => simp [CNF.size, copies]
  | succ r ih =>
    change CNF.size (Φ ++ copies r Φ) = _
    rw [show CNF.size (Φ ++ copies r Φ) = CNF.size Φ + CNF.size (copies r Φ) by
          simp [CNF.size, List.sum_append], ih, Nat.succ_mul, Nat.add_comm]

-- One source clause, repeated arbitrarily often in the output, and
-- arbitrarily many distinct source clause IDs collapsed to one output.
def source (r : Nat) : ThreeCNF := ⟨Unit, Fin (r+1), fun _ _ => ((), true)⟩
def one : CNF Unit := [[((), true), ((), true), ((), true)]]

theorem collapse (r : Nat) : (source r).Renamed id one := by
  refine ⟨fun _ _ eq => eq, fun C => ?_⟩
  constructor
  · intro h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨(⟨0, Nat.zero_lt_succ r⟩ : Fin (r+1)), rfl⟩
  · rintro ⟨_, rfl⟩
    exact List.mem_singleton.mpr rfl

theorem expansion (r : Nat) :
    (source 0).Renamed id (copies (r+1) one) ∧ CNF.size (copies (r+1) one) = (r+1)*3 :=
  ⟨renamed_copies (collapse 0) r, exact_size one (r+1)⟩

#eval Lean.versionString
#eval [1, 2, 10, 1000].map (fun r => (r, CNF.size (copies r one)))
#print axioms renamed_copies
#print axioms listing_copies
#print axioms collapse
#print axioms expansion
