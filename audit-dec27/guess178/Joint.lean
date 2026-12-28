import Guard
import Budget

/-! One machine and one exponent for all parameters. Only the input a is
supplied to this machine. Neither the trial predicate nor its first success
parameter needs to be decidable by the machine. -/
noncomputable section
namespace Audit178
open Complexity GraphIsomorphism

variable {α : Type} [Coded α] {β : α → Type} [∀ a, Coded (β a)]
  {n : α → ℕ} {f : ∀ a, β a} {good : α → ℕ → Prop}

/-- Using a larger successful parameter only relaxes the time allowance.
    This includes empty structures, for which the base of the power is zero. -/
theorem cost_mono {m D d : ℕ} (two : 2 ≤ D) (le : D ≤ d) :
    m ^ Nat.log 2 D ≤ m ^ Nat.log 2 d := by
  by_cases h : m = 0
  · rw [h, zero_pow (Nat.log_pos one_lt_two two).ne']
    exact Nat.zero_le _
  · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (Nat.log_mono_right le)

/-- The assumption is a single guarded computation over all eligible
    input/budget pairs, with a common output for each underlying input. -/
theorem one_machine (hn : PTime enc n)
    (up : ∀ a D d, 2 ≤ D → D ≤ d → good a D → good a d)
    (top : ∀ a, good a (max 2 (n a)))
    {reply : Eligible n → Tree → Tree} {price : Eligible n → ℕ}
    (computation : Computes (β := fun p : Eligible n => β p.1.1)
      (fun p => guarded (good p.1.1 (pick (n p.1.1) p.1.2)) (reply p))
      (sub enc fun p : α × ℕ => n p.1 ≤ p.2) price (fun p => f p.1.1)) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ a d, 2 ≤ d → good a d →
      M.Outputs (encode a) (encode (f a)) ((codeLength a + n a ^ Nat.log 2 d + 1) ^ c) := by
  classical
  have exists_good (a : α) : ∃ D, 2 ≤ D ∧ good a D :=
    ⟨_,le_max_left _ _,top a⟩
  let D (a : α) := Nat.find (exists_good a)
  have two (a : α) : 2 ≤ D a := (Nat.find_spec (exists_good a)).1
  have enough (a : α) : good a (D a) := (Nat.find_spec (exists_good a)).2
  have least (a : α) (d : ℕ) (hd : 2 ≤ d) (ok : good a d) : D a ≤ d :=
    Nat.find_min' (exists_good a) ⟨hd,ok⟩
  have cap (a : α) : D a ≤ max 2 (n a) := least a _ (le_max_left _ _) (top a)
  obtain ⟨trial,fast,sound,answers⟩ := trial_of_computes
    (β := fun p : Eligible n => β p.1.1) (f := fun p => f p.1.1)
    (good := fun p => good p.1.1 (pick (n p.1.1) p.1.2)) (reply := reply) computation
  obtain ⟨M,c,runs⟩ := uniform (f := f) hn two cap trial fast sound
    (fun p le => answers p (up _ _ _ (two _) le (enough _)))
  refine ⟨M,c,fun a d hd ok => (runs a).mono ?_⟩
  have le := cost_mono (m := n a) (two a) (least a d hd ok)
  exact Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add (Nat.le_refl (codeLength a)) le)
    (Nat.le_refl 1)) c

#print axioms cost_mono
#print axioms one_machine
end Audit178
