import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime.Calculus.MoreNumbers

/- The number controlling the running time need not be a computable input field.
   Try the largest parameter whose polynomial-time padding fits the current budget. -/
noncomputable section
namespace Audit178
open Complexity

def pick (n b : ℕ) : ℕ :=
  Nat.findGreatest (fun D => n ^ Nat.log 2 D ≤ b) (max 2 n)

theorem pick_bounds {n b : ℕ} (ok : n ≤ b) :
    2 ≤ pick n b ∧ pick n b ≤ max 2 n ∧ n ^ Nat.log 2 (pick n b) ≤ b := by
  have fit : n ^ Nat.log 2 2 ≤ b := by rw [show Nat.log 2 2 = 1 by decide, pow_one]; exact ok
  exact ⟨Nat.le_findGreatest (le_max_left _ _) fit, Nat.findGreatest_le _,
    Nat.findGreatest_spec (P := fun D => n ^ Nat.log 2 D ≤ b) (le_max_left _ _) fit⟩

theorem pick_target {n D : ℕ} (two : 2 ≤ D) (cap : D ≤ max 2 n) :
    n ≤ n ^ Nat.log 2 D ∧ D ≤ pick n (n ^ Nat.log 2 D) := by
  exact ⟨Nat.le_self_pow (Nat.log_pos one_lt_two two).ne' n, Nat.le_findGreatest cap le_rfl⟩

variable {α : Type} [Coded α] {β : α → Type} [∀ a, Coded (β a)]
  {n : α → ℕ}

theorem pick_ptime (hn : PTime enc n) :
    PTime (enc : α × ℕ → Tree) fun p => pick (n p.1) p.2 := by
  have first : PTime (enc : α × ℕ → Tree) fun p => n p.1 := hn.pull Prod.fst PTree.self.fst
  have second : PTime (enc : α × ℕ → Tree) fun p => p.2 := PTime.self.snd
  exact PTime.findGreatest (p := fun p D => n p.1 ^ Nat.log 2 D ≤ p.2) ((PTime.const 2).maxNat first)
    ((PDec.lt_pow second.weaken first.weaken ((PTime.const 2).log PTime.var)).not.congr fun _ => not_lt.symm)

abbrev Eligible (n : α → ℕ) := {p : α × ℕ // n p.1 ≤ p.2}

theorem uniform {f : ∀ a, β a} {target : α → ℕ} (hn : PTime enc n)
    (two : ∀ a, 2 ≤ target a) (cap : ∀ a, target a ≤ max 2 (n a))
    (trial : ∀ p : Eligible n, Option (β p.1.1))
    (efficient : PTime (sub enc fun p : α × ℕ => n p.1 ≤ p.2) trial)
    (sound : ∀ p y, trial p = some y → y = f p.1.1)
    (answers : ∀ p, target p.1.1 ≤ pick (n p.1.1) p.1.2 → trial p = some (f p.1.1)) :
    PolyTimeIn (fun a => n a ^ Nat.log 2 (target a)) f := by
  let run (a : α) (b : ℕ) : Option (β a) := if h : n a ≤ b then trial ⟨(a,b),h⟩ else none
  have first : PTime (enc : α × ℕ → Tree) fun p => n p.1 := hn.pull Prod.fst PTree.self.fst
  have fast : PTime (enc : α × ℕ → Tree) fun p => run p.1 p.2 :=
    PTime.dite (α := α × ℕ) (β := fun p => Option (β p.1)) (c := fun p => n p.1 ≤ p.2) (f := fun p h => trial ⟨p,h⟩) (g := fun _ _ => none)
      (.leNat first PTime.self.snd) efficient .none
  refine polyTimeIn_of_budget (g := run) fast ?_ (PTime.paddedBy_bound _).pbound ?_
  · intro a k y hy
    by_cases h : n a ≤ k
    · exact sound ⟨(a,k),h⟩ y (by simpa only [run, dite_eq_left h] using hy)
    · simp only [run, dite_eq_right h] at hy
      contradiction
  · intro a
    obtain ⟨fit, covers⟩ := pick_target (two a) (cap a)
    simp only [run, dite_eq_left fit]
    rw [answers _ covers]
    exact nofun

#print axioms pick_bounds
#print axioms pick_target
#print axioms pick_ptime
#print axioms uniform
end Audit178
