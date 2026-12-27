import Std

/-! Freeze the other entries and the coins. Queries to the remaining
entry may be repeated, and their addresses can depend on earlier bits. -/
namespace Probes187

inductive Test (I : Type)
  | leaf (yes : Bool)
  | ask (i : I) (no yes : Test I)

namespace Test
variable {I : Type}

def result (x : I → Bool) : Test I → Bool
  | .leaf y => y
  | .ask i l r => if x i then result x r else result x l

def cost (x : I → Bool) : Test I → Nat
  | .leaf _ => 0
  | .ask i l r => (if x i then cost x r else cost x l) + 1

def depth : Test I → Nat
  | .leaf _ => 0
  | .ask _ l r => max l.depth r.depth + 1

/-- Stop with yes before reading bit d+1. -/
def cut : Nat → Test I → Test I
  | _, .leaf y => .leaf y
  | 0, .ask _ _ _ => .leaf true
  | d+1, .ask i l r => .ask i (cut d l) (cut d r)

theorem cut_depth (d : Nat) (t : Test I) : (cut d t).depth ≤ d := by
  induction t generalizing d with
  | leaf => cases d <;> simp [cut, depth]
  | ask i l r hl hr =>
    cases d with
    | zero => simp [cut, depth]
    | succ d =>
      simp only [cut, depth]
      have := hl d
      have := hr d
      omega

theorem cut_exact (d : Nat) (t : Test I) (x : I → Bool) :
    result x (cut d t) = true ↔ result x t = true ∨ d < cost x t := by
  induction t generalizing d with
  | leaf => cases d <;> simp [result, cost, cut]
  | ask i l r hl hr =>
    cases d with
    | zero => simp [result, cost, cut]
    | succ d => cases hx : x i <;> simp [cut, result, cost, hx, hl d, hr d]

open Std Lean.Grind
variable {A : Type} [CommRing A]

def ind (b : Bool) : A := if b then 1 else 0

/-- A positive monomial only uses the set of indices in the list. -/
def monomial (L : List I) (x : I → Bool) : A := ind (L.all x)

theorem same_support {L M : List I} (eq : ∀ i, i ∈ L ↔ i ∈ M) :
    monomial (A := A) L = monomial M := by
  funext x
  have h : L.all x = M.all x := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, eq]
  rw [monomial, monomial, h]

inductive Span (d : Nat) : ((I → Bool) → A) → Prop
  | single (L : List I) (size : L.length ≤ d) : Span d (monomial L)
  | sub {f g : (I → Bool) → A} : Span d f → Span d g → Span d (fun x => f x - g x)
  | add {f g : (I → Bool) → A} : Span d f → Span d g → Span d (fun x => f x + g x)

theorem extra_bit {d : Nat} {f : (I → Bool) → A} (h : Span d f) (i : I) :
    Span (d+1) (fun x => if x i then f x else 0) := by
  induction h with
  | single L size =>
    have eq : (fun x : I → Bool => if x i then monomial (A := A) L x else 0) = monomial (i::L) := by
      funext x
      cases hx : x i <;> simp [monomial, ind, hx]
    rw [eq]
    exact .single _ (by simpa using size)
  | @sub f g _ _ hf hg =>
    have eq : (fun x : I → Bool => if x i then f x - g x else 0) =
        (fun x => (if x i then f x else 0) - (if x i then g x else 0)) := by
      funext x; cases hx : x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
    rw [eq]
    exact .sub hf hg
  | @add f g _ _ hf hg =>
    have eq : (fun x : I → Bool => if x i then f x + g x else 0) =
        (fun x => (if x i then f x else 0) + (if x i then g x else 0)) := by
      funext x; cases hx : x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
    rw [eq]
    exact .add hf hg

theorem shallow (t : Test I) (d : Nat) (h : t.depth ≤ d) :
    Span d (fun x => ind (A := A) (result x t)) := by
  induction t generalizing d with
  | leaf y =>
    have one : Span d (monomial (A := A) ([] : List I)) := .single [] (by simp)
    cases y with
    | true => exact one
    | false =>
      have eq : (fun x : I → Bool => ind (A := A) (result x (.leaf false))) =
          (fun x => monomial [] x - monomial [] x) := by
        funext x; simp only [result, ind, monomial, List.all_nil, Bool.false_eq_true, ↓reduceIte]; grind
      rw [eq]
      exact .sub one one
  | ask i l r hl hr =>
    rw [depth] at h
    cases d with
    | zero => omega
    | succ d =>
      have eq : (fun x => ind (A := A) (result x (ask i l r))) =
          (fun x => ind (result x l) +
            (if x i then ind (result x r) - ind (result x l) else 0)) := by
        funext x; cases hx : x i <;> simp only [result, hx, Bool.false_eq_true, ↓reduceIte] <;> grind
      rw [eq]
      exact .add (hl _ (by omega)) (extra_bit (.sub (hr d (by omega)) (hl d (by omega))) i)

#print axioms cut_depth
#print axioms cut_exact
#print axioms same_support
#print axioms extra_bit
#print axioms shallow
end Test
end Probes187
