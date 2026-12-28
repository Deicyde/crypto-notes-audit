import Alg178
import Trials178

/- The original query budget, but usable in the guarded recursion.
The proof is the calculation from Algorithms.lean, with the same
query solver. Its conclusion is already parametric in the oracle. -/
noncomputable section
namespace Audit178
open Complexity GraphIsomorphism Equiv PermGroups

theorem resources {α : Type} (O : α → Oracle) {e : α → Tree} {n d : α → ℕ}
    (schreier : Schreier) (cameron : Cameron) (time : HasTime e n d) (hn : PTime e n)
    (hd : PTime e d) (two : ∀ a, 2 ≤ d a) :
    Luks.Resources O e d n (fun a => min (d a) (n a) + 4) fun _ => 0 :=
  have le {m n : ℕ} (h : m ≤ n) : m + 4 ≤ (n + 2) ^ 2 := by nlinarith
  ⟨hd, two, time.pow_lg, answers schreier cameron (by polytime) (fun _ => by omega)
    (time.mono 1 (fun _ => le (min_le_right ..)) fun _ => le (min_le_left ..)).pow_lg, .const 0⟩

abbrev Jobs := Eligible StringInput.n
abbrev jobCode : Jobs → Tree := sub enc fun p : StringInput × ℕ => p.1.n ≤ p.2
abbrev jobSize (p : Jobs) := p.1.1.n
abbrev guess (p : Jobs) := Audit178.pick p.1.1.n p.1.2

def enough (c : ℕ) (I : StringInput) (d : ℕ) := Tame c d I.n (generated I.generators)

theorem input : PTime jobCode fun p => p.1.1 := PTree.self.fst
theorem size : PTime enc StringInput.n := by polytime

theorem job_resources (O : Jobs → Oracle) (schreier : Schreier) (cameron : Cameron) :
    Luks.Resources O jobCode guess jobSize (fun p => min (guess p) (jobSize p) + 4) fun _ => 0 := by
  have hn : PTime jobCode jobSize := size.pull (fun p : Jobs => p.1.1) input
  have hd : PTime jobCode guess := (pick_ptime size).restrict
  have hb : PTime jobCode fun p => p.1.2 := PTree.self.snd
  have time : HasTime jobCode jobSize guess :=
    .of_pow hn.pbound hd.pbound (hb.pbound.of_le fun p => (pick_bounds p.2).2.2)
  exact resources O schreier cameron time hn hd fun p => (pick_bounds p.2).1

theorem fits (p : Jobs) : guess p ≤ min (guess p) (jobSize p) + 4 := by
  have h : guess p ≤ max 2 (jobSize p) := (pick_bounds p.2).2.1
  omega

#print axioms resources
#print axioms input
#print axioms size
#print axioms job_resources
#print axioms fits
end Audit178
