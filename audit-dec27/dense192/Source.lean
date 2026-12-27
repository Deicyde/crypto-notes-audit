import Std
notation "ℕ" => Nat
notation "ℤ" => Int
namespace WordEquations

variable {α ι : Type}

/-! ## Word equations -/

/-- A string of letters and variables. -/
abbrev Pattern (α : Type) := List (α ⊕ ℕ)

/-- The letter `a`, as a symbol of such a string. -/
@[match_pattern] abbrev letter (a : α) : α ⊕ ℕ := .inl a

/-- The variable Xₙ. -/
@[match_pattern] abbrev var (n : ℕ) : α ⊕ ℕ := .inr n

/-- The word that a string of letters and variables becomes under the substitution `σ`. -/
def substitute (σ : ℕ → List α) (E : Pattern α) : List α :=
  E.flatMap fun
    | letter a => [a]
    | var n => σ n

/-- The indices of the variables in a string, listed once for each occurrence. -/
def occurrences (E : Pattern α) : List ℕ := E.filterMap Sum.getRight?

/-- An equation between two strings of letters and variables. -/
structure WordEquation (α : Type) where
  left : Pattern α
  right : Pattern α

/-- The substitution `σ` makes the two sides equal. -/
def WordEquation.IsSolution (E : WordEquation α) (σ : ℕ → List α) : Prop :=
  substitute σ E.left = substitute σ E.right

/-- Each variable occurs at most once on each side. -/
def WordEquation.IsRegular (E : WordEquation α) : Prop :=
  (occurrences E.left).Nodup ∧ (occurrences E.right).Nodup

/-- The two sides have the same variables, and each of them occurs exactly once on each side. -/
def WordEquation.IsStrictlyRegular (E : WordEquation α) : Prop :=
  (occurrences E.left).Nodup ∧ (occurrences E.left).Perm (occurrences E.right)

/-- The indices of the variables that occur in the equation. -/
def WordEquation.variables (E : WordEquation α) : List ℕ :=
  occurrences E.left ++ occurrences E.right

/-! ## Length constraints -/

/-- An affine form with integer coefficients. The pair `(c, i)` stands for the term `c * x i`. -/
structure AffineForm (ι : Type) where
  terms : List (ℤ × ι)
  const : ℤ

/-- The value of an affine form at a vector of natural numbers. -/
def AffineForm.eval (f : AffineForm ι) (x : ι → ℕ) : ℤ :=
  (f.terms.map fun (c, i) => c * (x i : ℤ)).sum + f.const

/-- One word equation with finitely many length constraints. The form `f` stands for the constraint
f(|X₀|, |X₁|, …) = 0. As in the paper's first example, it may mention variables that the equation does not. This adds
no power, since such a variable could be put in front of both sides. -/
structure ConstrainedEquation (α : Type) where
  equation : WordEquation α
  constraints : List (AffineForm ℕ)

/-- The substitution `σ` solves the equation and satisfies the constraints. -/
def ConstrainedEquation.IsSolution (I : ConstrainedEquation α) (σ : ℕ → List α) : Prop :=
  I.equation.IsSolution σ ∧ ∀ f ∈ I.constraints, f.eval (fun n => (σ n).length) = 0

/-- Every variable of the equation or of the constraints occurs exactly once on each side of the equation. -/
def ConstrainedEquation.IsStrictlyRegular (I : ConstrainedEquation α) : Prop :=
  I.equation.IsStrictlyRegular ∧ ∀ f ∈ I.constraints, ∀ t ∈ f.terms, t.2 ∈ I.equation.variables
/-- Puts the variable `ρ n` in place of the variable `n`. -/
def renameVars (ρ : ℕ → ℕ) (E : Pattern α) : Pattern α :=
  E.map fun
    | letter a => letter a
    | var n => var (ρ n)
/-- Renames the variables on both sides. -/
def rename (ρ : ℕ → ℕ) (E : WordEquation α) : WordEquation α := ⟨renameVars ρ E.left, renameVars ρ E.right⟩
end WordEquations
namespace WordEquations

variable {ι κ : Type}

namespace AffineForm
/-- Puts the unknown `φ i` in place of the unknown `i`. -/
def rename (φ : ι → κ) (f : AffineForm ι) : AffineForm κ := ⟨f.terms.map fun t => (t.1, φ t.2), f.const⟩
end AffineForm
end WordEquations
