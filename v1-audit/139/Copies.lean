import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Defs

namespace RepeatedSums
open Finset
variable {G H J I Y : Type} [AddCommGroup G] [AddCommGroup H]
  [Fintype H] [DecidableEq H] [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]

/-- Fix an assignment to all old variables and any scale. Summing over
    the new copy variables recovers exactly the original product. -/
theorem copy (β : H →+ G) (rep : J → G) (slot : G → J × H)
    (correct : ∀ v, rep (slot v).1 + β (slot v).2 = v)
    (x : G → I → Bool) (y : H → Y) (rule : (G → I → Bool) → (H → Y) → ℤ) :
    (∑ c : H → J → I → Bool, ∏ a : H,
      if c a = fun j => x (rep j + β a) then
        rule (fun v => c ((slot v).2 + a) (slot v).1) (fun b => y (b+a))
      else 0) =
    ∏ a : H, rule (fun v => x (v + β a)) (fun b => y (b+a)) := by
  classical
  let good := fun a j => x (rep j + β a)
  rw [sum_eq_single_of_mem good (mem_univ good)]
  · refine prod_congr rfl fun a _ => ?_
    rw [ite_eq_left (show good a = _ from rfl)]
    have restored : (fun v => good ((slot v).2 + a) (slot v).1) =
        (fun v => x (v + β a)) := by
      funext v
      simp only [good,map_add,← add_assoc,correct]
    rw [restored]
  · intro c _ ne
    obtain ⟨a,ha⟩ := Function.ne_iff.mp ne
    exact prod_eq_zero (mem_univ a) (ite_eq_right ha)

/-- Count binary gate inputs and two output wires. -/
theorem local_cost (s u : ℕ) (hu : 0 < u) :
    let g := s + 2*u
    s+u ≤ 2*s+4*u+2 ∧ g ≤ 2*s+4*u+2 ∧ 2*g+2 ≤ 2*s+4*u+2 ∧
    (4*u+2 ≤ 2*s → 2*s+4*u+2 ≤ 4*s) := by
  dsimp
  omega

#print axioms copy
#print axioms local_cost
end RepeatedSums
