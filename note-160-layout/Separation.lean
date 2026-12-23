import Dyadic

/-!
# The ordinary word-RAM separation

The target language chosen in Dyadic has a five-step program with
width narrow. It has no polynomial-time textbook program with any
linearly constructible subpolynomial width, including width itself.
The standard simulation in RAM/Textbook is allowed its full overhead.
-/
namespace SizeDepth.Effective.Dyadic
open Complexity Shared Filter

/-- Identity reduction. This uses the actual upstream time bound for one
round, with both required layout constructors in place. -/
theorem ordinary_ram {w k : ℕ → ℕ} {R : RAM} (hR : R.IsUniform)
    (fits : RAM.InputFits w k) (small : ExponentAtMost w 0)
    (easy : ∀ g ∈ [w,k], ConstructibleIn g fun n => n) (d : ℕ) :
    ¬ R.Decides w k target (power (↑(d+1 : ℕ))) := by
  intro solver
  have copy : InTime (fun x => x) (fun x : List Bool => x) fun x => power (↑(1 : ℕ)) x.length := by
    simpa only [power_natCast, pow_one] using (InTime.self (i := fun x : List Bool => x))
  apply outside (T := power (↑(d+2 : ℕ))) ⟨d+2,Eventually.of_forall (fun n => by
    rw [power_natCast]
    exact Nat.pow_le_pow_left n.le_succ _)⟩
  exact (atime_of_reduction (b := (↑(d+2 : ℕ))) hR fits small easy solver copy
    (by push_cast; linarith) (by norm_num) (by push_cast; linarith)
    (by push_cast; linarith)).1

open Classical in
/-- All running-time constants are allowed. The degree d+1 ranges over
all positive integers, and the additive constant handles the empty input. -/
theorem ordinary_textbook (w : ℕ → ℕ) (small : ExponentAtMost w 0)
    (easy : ConstructibleIn w fun n => n) (p : WordRAM.Program) (d C : ℕ) :
    ¬ ∀ x : List Bool, p.Outputs (w x.length) (x.map Bool.toNat) []
      [if x ∈ target then 1 else 0] (C * x.length ^ (d+1) + C) := by
  intro decides
  obtain ⟨R,c,one,hR,simulates⟩ := exists_ram_simulating p
  refine ordinary_ram (w := fun n => c * (w n + (n.log2 + c))) (k := fun _ => 1)
    hR (fun n => ?_) ?_ ?_ d ⟨C,fun x t late => ?_⟩
  · have wide : n.log2 + 1 ≤ c * (w n + (n.log2 + c)) := le_trans (by omega) (Nat.le_mul_of_pos_left _ one)
    have := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos wide)
    dsimp only
    omega
  · simp only [Nat.log2_eq_log_two]
    exact (small.add (ExponentAtMost.id.log.add_const le_rfl c)).const_mul c
  · simp only [List.forall_mem_cons]
    exact ⟨easy.longer small c, InTime.const _, nofun⟩
  · rw [power_natCast] at late
    rw [simulates _ x _ t ((decides x).mono late)]
    split <;> simp [*]

open Classical in
theorem separation :
    (∀ x : List Bool, WidthProgram.program.Outputs (narrow x.length) (x.map Bool.toNat) []
      [if x ∈ target then 1 else 0] 5) ∧
    (∀ (p : WordRAM.Program) (d C : ℕ), ¬ ∀ x : List Bool,
      p.Outputs (width x.length) (x.map Bool.toNat) []
        [if x ∈ target then 1 else 0] (C * x.length ^ (d+1) + C)) :=
  ⟨five,ordinary_textbook width (exponentAtMost_logarithm 2) (constructible_logarithm 2)⟩

#print axioms ordinary_ram
#print axioms ordinary_textbook
#print axioms separation
end SizeDepth.Effective.Dyadic
