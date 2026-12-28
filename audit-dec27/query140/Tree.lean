import Std
import DecisionTree

namespace Audit140
open Complexity

variable {I A B : Type}

def relabel (f : A → B) : DecisionTree I A → DecisionTree I B
  | .leaf a => .leaf (f a)
  | .query i next => .query i (fun b => relabel f (next b))

theorem relabel_eval (f : A → B) (t : DecisionTree I A) (x : I → Bool) :
    (relabel f t).eval x = f (t.eval x) := by
  induction t with
  | leaf a => rfl
  | query i next ih => exact ih (x i)

theorem relabel_depth (f : A → B) (t : DecisionTree I A) :
    (relabel f t).depth = t.depth := by
  induction t with
  | leaf a => rfl
  | query i next ih => simp [relabel,DecisionTree.depth,ih]

variable [DecidableEq I]

def remember (s : I → Option Bool) (i : I) (b : Bool) : I → Option Bool :=
  fun j => if i = j then some b else s j

def prune (s : I → Option Bool) : DecisionTree I A → DecisionTree I A
  | .leaf a => .leaf a
  | .query i next => match s i with
    | some b => prune s (next b)
    | none => .query i (fun b => prune (remember s i b) (next b))

def fresh (s : I → Option Bool) : DecisionTree I A → Prop
  | .leaf _ => True
  | .query i next => s i = none ∧ ∀ b, fresh (remember s i b) (next b)

theorem prune_depth (s : I → Option Bool) (t : DecisionTree I A) :
    (prune s t).depth ≤ t.depth := by
  induction t generalizing s with
  | leaf a => exact Nat.le_refl _
  | query i next ih =>
    simp only [prune, DecisionTree.depth]
    cases h : s i with
    | none =>
      simp only [DecisionTree.depth]
      have l := ih false (remember s i false)
      have r := ih true (remember s i true)
      omega
    | some b =>
      have w := ih b s
      cases b <;> simp only <;> omega

theorem prune_fresh (s : I → Option Bool) (t : DecisionTree I A) :
    fresh s (prune s t) := by
  induction t generalizing s with
  | leaf a => exact True.intro
  | query i next ih =>
    rw [prune]
    cases h : s i with
    | none => exact ⟨h, fun b => ih b _⟩
    | some b => exact ih b _

theorem prune_eval (s : I → Option Bool) (t : DecisionTree I A) (x : I → Bool)
    (h : ∀ i b, s i = some b → x i = b) : (prune s t).eval x = t.eval x := by
  induction t generalizing s with
  | leaf a => rfl
  | query i next ih =>
    rw [prune,DecisionTree.eval]
    cases e : s i with
    | some b =>
      rw [h _ _ e]
      exact ih b s h
    | none =>
      refine ih (x i) (remember s i (x i)) ?_
      intro j b hj
      unfold remember at hj
      split at hj
      · rename_i eq
        subst j
        exact Option.some.inj hj
      · exact h j b hj

theorem compile (f : A → B) (t : DecisionTree I A) :
    ∃ u : DecisionTree I B, u.depth ≤ t.depth ∧ fresh (fun _ => none) u ∧
      ∀ x, u.eval x = f (t.eval x) := by
  refine ⟨prune (fun _ => none) (relabel f t),?_,prune_fresh _ _,?_⟩
  · exact Nat.le_trans (prune_depth _ _) (Nat.le_of_eq (relabel_depth _ _))
  · intro x
    rw [prune_eval _ _ _ (by simp),relabel_eval]

/-- The three errors are measured in common integer units.
    These are the integer coefficients in the triangle inequalities. -/
theorem screening (p g y t e : Int)
    (good : -124*e ≤ p-g ∧ p-g ≤ 124*e) (rounded : -e ≤ y-g ∧ y-g ≤ e)
    (approx : -e ≤ p-t ∧ p-t ≤ e) : -126*e ≤ t-y ∧ t-y ≤ 126*e := by omega

theorem recovered (p y t e : Int) (positive : 0 < e)
    (test : -126*e ≤ t-y ∧ t-y ≤ 126*e) (approx : -e ≤ p-t ∧ p-t ≤ e) :
    -128*e < p-y ∧ p-y < 128*e := by omega

theorem slack : 58982401 * 32^3 < 2^26 * 31^3 := by decide +kernel

/-- Unnormalized Hadamard, separately on each real and imaginary part. -/
def had (v : Int × Int) := (v.1+v.2,v.1-v.2)
def phase (b : Bool) (v : Int × Int) := (v.1,if b then -v.2 else v.2)

theorem xor_call (b : Bool) (v : Int × Int) :
    had (phase b (had v)) = if b then (2*v.2,2*v.1) else (2*v.1,2*v.2) := by
  cases b <;> simp [had,phase] <;> constructor <;> omega

#print axioms relabel_eval
#print axioms relabel_depth
#print axioms prune_depth
#print axioms prune_fresh
#print axioms prune_eval
#print axioms compile
#print axioms screening
#print axioms recovered
#print axioms slack
#print axioms xor_call

end Audit140
