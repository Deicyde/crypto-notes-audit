import Shared.Complexity.Definitions.TuringMachine

/-!
# Keep the first printed bit

Every transition before the first printed bit is unchanged. The
transition printing that bit also halts, with no extra steps.
-/

namespace SizeDepth.Strict
open Complexity

def first (M : TuringMachine) : TuringMachine where
  states := M.states
  tapes := M.tapes
  start := M.start
  action q b w :=
    let a := M.action q b w
    { a with next := if a.print.isSome then none else a.next }

private def copy (M : TuringMachine) (c : M.Config) : (first M).Config :=
  ⟨c.state, c.inputHead, c.tape, c.head, c.output⟩

private def Sync (M : TuringMachine) (c : M.Config) (d : (first M).Config) : Prop :=
  (c.output = [] ∧ d = copy M c) ∨
    ∃ b ys, c.output = b :: ys ∧ d.state = none ∧ d.output = [b]

private theorem step_sync (M : TuringMachine) (x : List Bool)
    (c : M.Config) (d : (first M).Config) (h : Sync M c d) :
    Sync M (M.step x c) ((first M).step x d) := by
  rcases h with ⟨empty,rfl⟩ | ⟨b,ys,emitted,stop,out⟩
  · cases cs : c.state with
    | none =>
      left
      simp only [TuringMachine.step, copy, cs, empty, true_and]
    | some q =>
      let a := M.action q (TuringMachine.inputCell x c.inputHead) fun k => c.tape k (c.head k)
      cases pr : a.print with
      | none =>
        left
        dsimp only [a] at pr
        simp [TuringMachine.step, copy, first, cs, empty, pr]
      | some b =>
        right
        refine ⟨b,[],?_⟩
        dsimp only [a] at pr
        simp [TuringMachine.step, copy, first, cs, empty, pr]
  · right
    cases cs : c.state with
    | none => exact ⟨b,ys,by simp [TuringMachine.step, cs, emitted, stop, out]⟩
    | some q =>
      let a := M.action q (TuringMachine.inputCell x c.inputHead) fun k => c.tape k (c.head k)
      exact ⟨b,ys ++ a.print.toList,by simp [TuringMachine.step, cs, emitted, stop, out, a]⟩

theorem first_bit (M : TuringMachine) (x : List Bool) (t : Nat) (b : Bool)
    (printed : (M.run x t).output.head? = some b) : (first M).Outputs x [b] t := by
  have sync : Sync M (M.run x t) ((first M).run x t) := by
    clear printed
    induction t with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ t ih => exact step_sync M x _ _ ih
  rcases sync with ⟨empty,_⟩ | ⟨z,ys,emitted,stop,out⟩
  · simp [empty] at printed
  · simp [emitted] at printed
    exact ⟨stop,printed ▸ out⟩

#print axioms first_bit
end SizeDepth.Strict
