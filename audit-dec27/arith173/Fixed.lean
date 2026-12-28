import Transport

/-! Specialize both kinds of reduction to one prescribed target input.
The false-clause form uses a single leaf, even when other trees would
compute the constant function. -/
namespace ArithCheck173
open Complexity DepthHierarchy DepthHierarchy.Arithmetic

def Fixed (A : ThreeCNF) (Q : Arithmetic.Formula 2) (k b : ℕ) : Prop :=
  ∃ R : SearchReduction A Q k, R.input = .leaf b

def FixedP (P : Arithmetic.Formula 2) (a : ℕ) (Q : Arithmetic.Formula 2) (k b : ℕ) : Prop :=
  ∃ R : Reduction P a Q k, ∀ α, R.input α = b

variable {A B : ThreeCNF} {P Q : Arithmetic.Formula 2} {unsat : Arithmetic.Formula 1}
  {d a k b : ℕ}

theorem Fixed.map (f : Trim173.Hom A B) (h : Fixed A Q k b) : Fixed B Q k b := by
  obtain ⟨R, hb⟩ := h
  refine ⟨transport f R, ?_⟩
  change relabel f.var id R.input = .leaf b
  rw [hb]
  rfl

/-- Replacing a tree with constant evaluation by a leaf preserves the
budget and the oracle and solution trees. -/
theorem Fixed.iff_constant :
    Fixed A Q k b ↔ ∃ R : SearchReduction A Q k, ∀ ξ, R.input.eval ξ = b := by
  constructor
  · rintro ⟨R, hb⟩
    exact ⟨R, fun ξ => by rw [hb]; rfl⟩
  · rintro ⟨R, hb⟩
    refine ⟨⟨.leaf b, R.oracle, R.solution, ?_, Nat.zero_le _, R.oracle_shallow,
      R.solution_shallow, ?_⟩, rfl⟩
    · intro ξ
      have small := R.input_short ξ
      rw [hb ξ] at small
      exact small
    · intro ξ y h
      apply R.correct ξ y
      rw [hb ξ]
      exact h

/-- The substitution of the pinned FalseClauseProblem.searchReduction
with the input tree replaced by the prescribed leaf. -/
theorem FixedP.toEta (H : FalseClauseProblem d P unsat) (pos : a ≠ 0)
    (h : FixedP P a Q k b) : Fixed (eta d a) Q k b := by
  obtain ⟨R, hb⟩ := h
  obtain ⟨var, clause, finds⟩ := H.finds a pos
  have renamed {β} {f : (ℕ → Bool) → β} (t : HasDecisionTree f k) :
      HasDecisionTree (fun ξ => f fun v => ξ (var v)) k := by
    simpa using t.comp fun v => .input (var v)
  choose U depthU evalU using fun v => renamed (R.oracle_shallow v)
  choose S depthS evalS using fun y => (renamed (R.solution_shallow y)).map clause
  have small : b.size ≤ k := by
    have low := R.input_short (fun _ => false)
    rw [hb] at low
    exact low
  refine ⟨⟨.leaf b, U, S, fun _ => small, Nat.zero_le _, depthU, depthS, ?_⟩, rfl⟩
  intro ξ y ok
  simp only [evalU, evalS] at ok ⊢
  apply finds ξ _
  apply R.correct (fun v => ξ (var v)) y
  rw [hb]
  exact ok

#print axioms Fixed.map
#print axioms Fixed.iff_constant
#print axioms FixedP.toEta
end ArithCheck173
