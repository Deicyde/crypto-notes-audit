import RamLinearTime.Statements
import RamLinearTime.Separation.Padding
import Shared.Complexity.WordRAM.Hierarchy

-- @removals
end
-- @easy
end RamLinearTime

open Lean in
run_cmd do
  let env ← getEnv
  for n in [`RamLinearTime.speedup, `RamLinearTime.subquadratic,
            `RamLinearTime.exists_hard, `RamLinearTime.separation] do
    if (env.find? n).isSome then throwError "unexpected upstream proof in environment"

namespace RamLinearTime.OnlyPowers
open Complexity.WordRAM Filter

/-- Only the equivalence for deadlines 2^j in [n,n^3]. No totality or input-fit premise. -/
def Test : Prop :=
  ∀ U : Machine, ∃ (V : Machine) (C K : ℕ), ∀ (x : Input) (j : ℕ),
    x.length ≤ 2^j → 2^j ≤ x.length^3 →
    let m := certificateLength C (2^j)
    (U.Outputs x.entries [1] (2^j) ↔
      ∃ y ∈ strings (2 ^ V.wordLength x.entries) m, Convinces V (K*m) x (2^j) y)

def cap (a n : ℕ) := min (2 * (a + 1) * n^2) (n^3)
def tick (a n : ℕ) := 2 ^ (cap a n).log2

theorem computed (a : ℕ) : Constructible (tick a) := by
  intro α input T n hn _
  have h : Computed input T (fun x => cap a (n x)) := by
    dsimp only [cap]
    const_time
  exact h.two_pow_log2

theorem lower (a n : ℕ) : n ≤ tick a n := by
  by_cases h : n ≤ 1
  · exact h.trans Nat.one_le_two_pow
  have first : 2*n ≤ 2*(a+1)*n^2 :=
    Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
  have second : 2*n ≤ n^3 := by
    rw [show (3:ℕ) = 2 + 1 from rfl, pow_succ]
    exact Nat.mul_le_mul_right _ (le_trans (show 2 ≤ n by omega) (Nat.le_self_pow two_ne_zero _))
  have hcap : 2*n ≤ cap a n := le_min first second
  have top : cap a n < tick a n * 2 := Nat.lt_log2_self
  omega

theorem bounded (a n : ℕ) (two : 2 ≤ n) :
    tick a n ≤ 2*(a+1)*n^2 ∧ tick a n ≤ n^3 := by
  have ne : cap a n ≠ 0 := by
    have : 0 < n := by omega
    unfold cap
    positivity
  exact le_min_iff.mp (Nat.log2_self_le ne)

theorem late (a n : ℕ) (large : 2*(a+1) ≤ n) : (a+1)*n^2 ≤ tick a n := by
  have small : 2*(a+1)*n^2 ≤ n^3 := by
    rw [show (3:ℕ) = 1+2 from rfl, pow_add, pow_one]
    exact Nat.mul_le_mul_right _ large
  have top : cap a n < tick a n * 2 := Nat.lt_log2_self
  rw [cap, min_eq_left small, Nat.mul_assoc] at top
  omega

theorem fast (test : Test) (easy : ∀ L ∈ NTIME fun n => n, EventuallyEasy L)
    (U : Machine) (K₀ : ℕ) : ∃ T : ℕ → ℕ, (∀ C, ∃ B, ∀ x : Input, C * T x.length ≤ x.length ^ 2 + B) ∧
    Decided Input.entries (fun x => T x.length) fun x => U.Outputs x.entries [1] (tick K₀ x.length) := by
  let t := tick K₀
  have ht : Constructible t := computed K₀
  have lower := OnlyPowers.lower K₀
  obtain ⟨V, C₁, K, certifies⟩ := test U
-- @phase
  refine ⟨fun n => F₂ (m₂ n), fun C => ?_, finds.congr fun q =>
    certifies q.1 (cap K₀ q.1.length).log2 (lower _) (bounded _ _ q.1.two_le).2⟩
  have quadratic (x : Input) : m₂ x.length * s x.length ≤ 2 * ((C₁ + 1) * (2 * (K₀ + 1)) + 1) * x.length ^ 2 := by
    have ht' : t x.length ≤ 2 * (K₀ + 1) * x.length ^ 2 := (bounded _ _ x.two_le).1
    generalize x.length = n at ht' ⊢
-- @budget
      _ ≤ 2 * (C₁ * (2*(K₀+1)*n^2) + (2*(K₀+1)*n^2) + n*n) := by
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ ht') ht') _)
      _ = _ := by ring
-- @absorb

theorem hard_language (test : Test) : ∃ L ∈ NTIME fun n => n, ¬ EventuallyEasy L := by
-- @hierarchy
  obtain ⟨T, fast, decided⟩ := OnlyPowers.fast test easy U (2 * K₀)
-- @machine
  have computes (x : Input) (large : 2 * (2 * K₀ + 1) ≤ x.length) :
      M.Outputs x.entries [D x.entries] (K * (T x.length + x.length.log2 + 1)) := by
-- @bit
    have accepts : U.Outputs x.entries [1] (tick (2*K₀) x.length) ↔ D x.entries = 1 :=
      outputs_one_iff ((same ▸ decides x.entries).mono (le_trans (by linarith [Nat.mul_le_mul_left K₀ one])
        (late _ _ large)))
    simpa only [accepts, same, x.scale_eq] using outputs x
  obtain ⟨n, large⟩ : ∃ n, n₀ + 4 * K * C + B + 2 + 2 * (2 * K₀ + 1) ≤ n := ⟨_, le_rfl⟩
-- @witness
  replace slow := slow _ (computes x (by show 2*(2*K₀+1) ≤ entries.length; omega))
-- @contradiction

theorem separation_from_test (test : Test) : Separation :=
  let ⟨L, mem, hard⟩ := hard_language test
  ⟨L, mem, fun easy => hard easy.eventuallyEasy⟩

#print axioms computed
#print axioms lower
#print axioms bounded
#print axioms late
#print axioms fast
#print axioms hard_language
#print axioms separation_from_test

end RamLinearTime.OnlyPowers
