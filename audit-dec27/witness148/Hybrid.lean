import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Replace the labels one by one, preserving all tables. Neither the
predictors nor their errors need to be independent. -/
noncomputable section
namespace Hybrid148
open Finset

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1

variable {Ω X : Type} [Fintype Ω] [Fintype X]

def avg (d : Law Ω) (f : Ω → ℝ) := ∑ x, d.w x * f x

theorem compare (d : Law Ω) (f g : Ω → ℝ) (c : ℝ) (le : ∀ x, f x ≤ g x + c) :
    avg d f ≤ avg d g + c := by
  refine (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (le i) (d.pos i))).trans_eq ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,d.mass,one_mul,avg]

theorem swap (d : Law Ω) (e : Law X) (f : Ω → X → ℝ) :
    avg d (fun x => avg e (f x)) = avg e (fun y => avg d (fun x => f x y)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

structure Stage (Ω : Type) [Fintype Ω] where
  yes : Law Ω
  no : Law Ω
  gap : ℝ

/-- In both experiments the table has the same balanced mixture law.
Only the pairing with the given label changes. -/
def joint (s : Stage Ω) (c : Bool) : Law (Ω × Bool) where
  w p := if c then (if p.2 then s.yes.w p.1 else s.no.w p.1) / 2
         else (s.yes.w p.1 + s.no.w p.1) / 4
  pos p := by
    obtain ⟨x,b⟩ := p
    cases c <;> cases b <;> simp <;> linarith [s.yes.pos x, s.no.pos x]
  mass := by
    cases c <;> simp only [Fintype.sum_prod_type,Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte, sum_add_distrib,div_eq_mul_inv,← sum_mul,s.yes.mass,s.no.mass] <;> norm_num

def gap (s : Stage Ω) (f : Ω × Bool → ℝ) (b : Bool) :=
  avg s.yes (fun x => f (x,b)) - avg s.no (fun x => f (x,b))

theorem quarter (s : Stage Ω) (f : Ω × Bool → ℝ) :
    4 * (avg (joint s true) f - avg (joint s false) f) =
      gap s f true - gap s f false := by
  simp only [gap,avg,Fintype.sum_prod_type,Fintype.sum_bool,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  simp [joint]
  ring

theorem local_bound (s : Stage Ω) (f : Ω × Bool → ℝ)
    (h : ∀ b, |gap s f b| ≤ s.gap) :
    avg (joint s true) f ≤ avg (joint s false) f + s.gap / 2 := by
  linarith [quarter s f,(abs_le.mp (h true)).2,(abs_le.mp (h false)).1]

def run (c : Bool) : List (Stage Ω) → (List (Ω × Bool) → ℝ) → ℝ
  | [], f => f []
  | s :: ss, f => avg (joint s c) (fun x => run c ss (fun t => f (x :: t)))

theorem move (c : Bool) (ss : List (Stage Ω)) (d : Law X) (f : X → List (Ω × Bool) → ℝ) :
    avg d (fun x => run c ss (f x)) = run c ss (fun t => avg d (fun x => f x t)) := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih =>
    simp only [run]
    rw [swap d (joint s c) (fun x y => run c ss (fun t => f x (y :: t)))]
    exact congrArg (avg (joint s c)) (funext fun y => ih (fun x t => f x (y :: t)))

theorem run_le (c : Bool) (ss : List (Stage Ω)) (f g : List (Ω × Bool) → ℝ)
    (d : ℝ) (h : ∀ t, f t ≤ g t + d) : run c ss f ≤ run c ss g + d := by
  induction ss generalizing f g with
  | nil => exact h []
  | cons s ss ih =>
    simp only [run]
    exact compare _ _ _ d (fun x => ih (fun t => f (x :: t)) (fun t => g (x :: t)) (fun t => h _))

/-- Freeze every other coordinate. Each supplied label bit gives one test. -/
def slices : List (Stage Ω) → (List (Ω × Bool) → ℝ) → Prop
  | [], _ => True
  | s :: ss, f =>
    (∀ t b, |gap s (fun x => f (x :: t)) b| ≤ s.gap) ∧
    (∀ x, slices ss (fun t => f (x :: t)))

def cost : List (Stage Ω) → ℝ
  | [] => 0
  | s :: ss => s.gap / 2 + cost ss

theorem hybrid (ss : List (Stage Ω)) (f : List (Ω × Bool) → ℝ) (h : slices ss f) :
    run true ss f ≤ run false ss f + cost ss := by
  induction ss generalizing f with
  | nil => simp [run,cost]
  | cons s ss ih =>
    obtain ⟨a,b⟩ := (show _ ∧ _ from h)
    simp only [run,cost]
    refine (compare _ _ (fun x => run false ss (fun t => f (x :: t))) (cost ss)
      (fun x => ih _ (b x))).trans ?_
    rw [← add_assoc]
    apply add_le_add_left
    rw [move false ss (joint s true) (fun x t => f (x :: t)),
      move false ss (joint s false) (fun x t => f (x :: t))]
    exact run_le _ _ _ _ _ (fun t => local_bound s _ (a t))

#print axioms compare
#print axioms swap
#print axioms quarter
#print axioms local_bound
#print axioms move
#print axioms run_le
#print axioms hybrid
end Hybrid148
end
