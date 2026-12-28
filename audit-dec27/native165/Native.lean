import RamLinearTime.Separation
import RamLinearTime.InMemory.Speedup
import RamLinearTime.Background.Growth

/- The original instruction, input, output, and run types are in scope.
   Adapt the earlier proof's iteration notation to Mathlib. -/
abbrev iterate165 {α : Type} (f : α → α) (k : ℕ) (x : α) := f^[k] x

theorem it_zero {α : Type} (f : α → α) (x : α) : iterate165 f 0 x = x := rfl

theorem it_succ {α : Type} (f : α → α) (k : ℕ) (x : α) :
    iterate165 f (k+1) x = f (iterate165 f k x) :=
  Function.iterate_succ_apply' f k x

/-- Only nondependent registers or memory entries occur in the verifier. -/
theorem update_eq_165 {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    Function.update f k v = fun i => if i = k then v else f i := by
  funext i
  by_cases eq : i = k
  · subst i
    simp
  · simp [eq]
