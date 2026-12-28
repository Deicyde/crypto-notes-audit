import Mathlib.Order.WellQuasiOrder
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace Rays

/-- Restrict to the finite set of names occurring in the template. -/
theorem direction {V : Type} [Finite V] (first : V) (X : ℕ → V → ℕ)
    (inc : StrictMono fun i => X i first) :
    ∃ u v : ℕ, X u first < X v first ∧ ∀ j, X u j ≤ X v j := by
  obtain ⟨u,v,lt,le⟩ := wellQuasiOrdered_le X
  exact ⟨u,v,inc lt,le⟩

variable {V : Type}

/-- Identical evaluation convention to WordEquations.AffineForm.eval.
    No sign restrictions, no assumption that the terms use distinct names. -/
def value (ts : List (ℤ × V)) (x : V → ℕ) : ℤ :=
  (ts.map fun t => t.1 * (x t.2 : ℤ)).sum

theorem identity (ts : List (ℤ × V)) (base low high : V → ℕ)
    (le : ∀ j, low j ≤ high j) (k : ℕ) :
    value ts (fun j => base j + k * (high j - low j)) =
    value ts base + k * (value ts high - value ts low) := by
  induction ts with
  | nil => simp [value]
  | cons t ts ih =>
    simp only [value,List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_mul,
      Int.ofNat_sub (le _)] at *
    rw [ih]
    ring

theorem preserve (ts : List (ℤ × V)) (c : ℤ) (base low high : V → ℕ)
    (le : ∀ j, low j ≤ high j) (hb : value ts base + c = 0)
    (hl : value ts low + c = 0) (hh : value ts high + c = 0) (k : ℕ) :
    value ts (fun j => base j + k * (high j - low j)) + c = 0 := by
  rw [identity ts base low high le k, show value ts high = value ts low by omega]
  simpa using hb

#print axioms direction
#print axioms preserve
end Rays
