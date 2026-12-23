import DomainBridge
import SizeDepth.RAM.Textbook

/-!
# The padded-input promise for fixed word-RAM programs

The simulation is the one in note 160, RAM/Textbook.lean. The program
is unrestricted on every input outside the padded image.
-/

namespace SizeDepth.GuessedPacking.Domain
open Complexity Shared

open Classical in
/-- Even when the input is promised to be a padded formula,
no fixed program with any subpolynomial word-width schedule has this bound. -/
theorem textbook_padded {ε : ℝ} (N : ℕ) (pos : 0 < ε) (small : ε < 1 / 3)
    (w : ℕ → ℕ) (short : ExponentAtMost w 0) :
    ¬ ∃ (p : WordRAM.Program) (c : ℕ), ∀ x : List Bool, PaddedImage N x →
      p.Outputs (w x.length) (x.map Bool.toNat) [] [if x ∈ QBF then 1 else 0]
        (c * power (4 / 3 - ε) x.length + c) := by
  rintro ⟨p, C, decides⟩
  obtain ⟨R, c, one, uniform, simulates⟩ := exists_ram_simulating p
  refine not_decides_padded (w := fun n => c * (w n + (n.log2 + c))) (k := fun _ => 1)
    N pos small uniform (fun n => ?_) ?_ ⟨C, fun x closed t late => ?_⟩
  · have wide : n.log2 + 1 ≤ c * (w n + (n.log2 + c)) := le_trans (by omega) (Nat.le_mul_of_pos_left _ one)
    have := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos wide)
    dsimp only
    omega
  · simp only [Nat.log2_eq_log_two]
    exact (short.add (ExponentAtMost.id.log.add_const le_rfl c)).const_mul c
  · rw [simulates _ x _ t ((decides x closed).mono late)]
    split <;> simp [*]

open Classical in
/-- The input can be required to have any minimum length. All inputs in
the chosen promise at one length share the same prescribed prefix. -/
theorem missed_deadline {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3)
    (w : ℕ → ℕ) (short : ExponentAtMost w 0) (p : WordRAM.Program) (N C : ℕ) :
    ∃ x : TapeWord, PaddedImage N x ∧ ClosedInput x ∧ N ≤ x.length ∧
      (∃ tail, x = commonPrefix N x.length ++ tail ∧ 4*(N+1)*tail.length < x.length) ∧
      ¬ p.Outputs (w x.length) (x.map Bool.toNat) []
        [if x ∈ QBF then 1 else 0] (C * power (4 / 3 - ε) x.length + C) := by
  by_contra absent
  apply textbook_padded N pos small w short
  refine ⟨p,C,fun x h => ?_⟩
  obtain ⟨large,pref⟩ := h.long_prefix
  exact Classical.byContradiction fun miss => absent ⟨x,h,h.closed,large,pref,miss⟩

#print axioms textbook_padded
#print axioms missed_deadline

end SizeDepth.GuessedPacking.Domain
