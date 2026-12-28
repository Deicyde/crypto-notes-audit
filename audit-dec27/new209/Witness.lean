import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Lattice.Nat

/-! Note 209. The six marked excerpts are verbatim from Anthropic’s
OrDegree sources at a9d52cd, CC0. The surrounding proofs are independent. -/

noncomputable section

-- source Facts 12-26
namespace OrDegree

open Finset Function

/-- A real multilinear polynomial, with one coefficient for each set of variables. -/
structure Multilinear (ι : Type) where
  coeff : Finset ι → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-! ## Monomials, derivatives and restrictions -/

namespace Multilinear

variable (Q : Multilinear ι) {S T W : Finset ι}
-- end source

-- source Facts 30-30
def monomials : Finset (Finset ι) := {S | Q.coeff S ≠ 0}
-- end source

end Multilinear
end OrDegree

-- source Rounds/Score 16-57
namespace OrDegree

open Finset

variable {ι : Type} {κ D : ℕ} {life life' : ι → ℕ} {S W : Finset ι}

/-- The lifetimes that remain after `j` rounds. Lifetimes of `j` or less all become `0`, and so are forgotten. -/
def after (j : ℕ) (life : ι → ℕ) : ι → ℕ := fun i => life i - j

theorem after_after (b j : ℕ) (life : ι → ℕ) : after b (after j life) = after (j + b) life :=
  funext fun _ => Nat.sub_sub _ _ _

theorem after_le (j : ℕ) (life : ι → ℕ) : after j life ≤ life := fun _ => Nat.sub_le _ _

/-! ## Durability -/

/-- **Equation (5.1).** Think of a staircase with room for `κ` variables on each step, on which a variable may stand no
higher than its lifetime. The term for `c` bounds the number of variables of `S` that fit, by counting those above and below
height `c`. -/
def durability (κ : ℕ) (life : ι → ℕ) (S : Finset ι) : ℕ := ⨅ c, #{i ∈ S | c < life i} + κ * c

theorem durability_le (κ : ℕ) (life : ι → ℕ) (S : Finset ι) (c : ℕ) :
    durability κ life S ≤ #{i ∈ S | c < life i} + κ * c := Nat.sInf_le ⟨c, rfl⟩

theorem le_durability (h : ∀ c, D ≤ #{i ∈ S | c < life i} + κ * c) : D ≤ durability κ life S := le_ciInf h

theorem durability_le_card (κ : ℕ) (life : ι → ℕ) (S : Finset ι) : durability κ life S ≤ #S :=
  (durability_le κ life S 0).trans (card_filter_le _ _)

theorem durability_mono (κ : ℕ) (hlife : life' ≤ life) (hW : W ⊆ S) : durability κ life' W ≤ durability κ life S :=
  le_durability fun c => (durability_le κ life' W c).trans <| Nat.add_le_add_right (card_le_card fun i hi =>
    mem_filter.2 ⟨hW (mem_filter.1 hi).1, (mem_filter.1 hi).2.trans_le (hlife i)⟩) _

/-- In `b` rounds, durability falls by at most `κ b`. -/
theorem durability_sub_le (κ : ℕ) (life : ι → ℕ) (S : Finset ι) (b : ℕ) :
    durability κ life S - κ * b ≤ durability κ (after b life) {i ∈ S | b < life i} := by
  refine le_durability fun c => ?_
  have same : {i ∈ {i ∈ S | b < life i} | c < after b life i} = {i ∈ S | c + b < life i} := by
    rw [filter_filter]
    exact filter_congr fun i _ => by rw [after]; omega
  rw [same, Nat.sub_le_iff_le_add, add_assoc, ← mul_add]
  exact durability_le κ life S (c + b)
-- end source

-- source Rounds/Score 73-83
/-- The score rewards a monomial both for being large and for being long-lived. -/
def score (κ : ℕ) (life : ι → ℕ) (S : Finset ι) : ℕ := #S + durability κ life S

variable [Fintype ι]

/-- The best score `Φ` of a monomial. -/
def bestScore (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) : ℕ := Q.monomials.sup (score κ life)

/-- **Definition 5.2.** Some monomial with the best score is durable, except for fewer than `κ` of its variables. -/
def IsGood (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) : Prop :=
  ∃ S ∈ Q.monomials, score κ life S = bestScore κ Q life ∧ #S < durability κ life S + κ
-- end source

end OrDegree

-- source Rounds/Unions 17-34
namespace OrDegree

open Finset Function

variable {ι : Type} [Fintype ι] {κ b D : ℕ} {life : ι → ℕ} {Q : Multilinear ι} {S W : Finset ι}

/-- **Equation (5.2).** The sets of surviving variables that have durability at least `D`. -/
def candidates (κ : ℕ) (life : ι → ℕ) (D : ℕ) : Finset (Finset ι) :=
  {W | (∀ i ∈ W, 0 < life i) ∧ D ≤ durability κ life W}

theorem mem_candidates : W ∈ candidates κ life D ↔ (∀ i ∈ W, 0 < life i) ∧ D ≤ durability κ life W := by
  simp [candidates]

/-- What is left of a durable set after `b` rounds is a candidate. -/
theorem filter_mem_candidates (h : D ≤ durability κ life S) (b : ℕ) :
    {i ∈ S | b < life i} ∈ candidates κ (after b life) (D - κ * b) :=
  mem_candidates.2 ⟨fun _ hi => Nat.sub_pos_of_lt (mem_filter.1 hi).2,
    (Nat.sub_le_sub_right h _).trans (durability_sub_le κ life S b)⟩
-- end source

end OrDegree

namespace OrDegree
open Finset

-- source Rounds/GoodRound 16-23
variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ b D D' : ℕ} {life : ι → ℕ} {Q : Multilinear ι} {S W : Finset ι}

omit [DecidableEq ι] in
/-- **Step 1.** A candidate is large, and a set that contains it is durable. -/
theorem le_of_mem_candidates (hW : W ∈ candidates κ (after b life) D') (sub : W ⊆ S) :
    D' ≤ #W ∧ D' ≤ durability κ life S :=
  have durable := (mem_candidates.1 hW).2
  ⟨durable.trans (durability_le_card _ _ _), durable.trans (durability_mono κ (after_le b life) sub)⟩
-- end source

end OrDegree

namespace Witness209
open Finset OrDegree

variable {ι : Type} {k h b D : ℕ} {lives : ι → ℕ} {S W T : Finset ι}

def cap (h : ℕ) (life : ι → ℕ) (i : ι) : ℕ := min (life i) h

theorem capped (k h : ℕ) (life : ι → ℕ) (S : Finset ι) :
    durability k (cap h life) S = min (durability k life S) (k*h) := by
  apply le_antisymm
  · refine le_min (durability_mono k (fun i => min_le_left (life i) h) (Finset.Subset.refl S)) ?_
    have stop : {i ∈ S | h < cap h life i} = ∅ := by
      ext i
      simp [cap]
    have e := durability_le k (cap h life) S h
    rwa [stop, card_empty, zero_add] at e
  · apply le_durability
    intro c
    by_cases lt : c < h
    · have same : {i ∈ S | c < cap h life i} = {i ∈ S | c < life i} := by
        ext i
        simp [cap,lt]
      rw [same]
      exact (min_le_left _ _).trans (durability_le k life S c)
    · exact (min_le_right _ _).trans ((Nat.mul_le_mul_left k (by omega)).trans (Nat.le_add_left _ _))

variable [Fintype ι] {Q : Multilinear ι}

/-- Equation (5.2) in the paper, indexing the cost by its c minus one. -/
theorem paper_candidates :
    W ∈ candidates k (after b lives) (D-k*b) ↔
    (∀ i ∈ W, b < lives i) ∧
      ∀ u, b ≤ u → D ≤ #{i ∈ W | u < lives i} + k*u := by
  have atStep (c : ℕ) :
      D-k*b ≤ #{i ∈ W | c < after b lives i} + k*c ↔
      D ≤ #{i ∈ W | c+b < lives i} + k*(c+b) := by
    have eq : {i ∈ W | c < after b lives i} = {i ∈ W | c+b < lives i} :=
      filter_congr fun i _ => by rw [after]; omega
    rw [eq,Nat.sub_le_iff_le_add,Nat.mul_add,add_assoc]
  rw [mem_candidates]
  constructor
  · rintro ⟨alive,durable⟩
    refine ⟨fun i hi => Nat.lt_of_sub_pos (alive i hi),fun u hu => ?_⟩
    have t := (atStep (u-b)).mp (durable.trans (durability_le _ _ _ _))
    rwa [Nat.sub_add_cancel hu] at t
  · rintro ⟨alive,all⟩
    exact ⟨fun i hi => Nat.sub_pos_of_lt (alive i hi),
      le_durability fun c => (atStep c).mpr (all _ (Nat.le_add_left _ _))⟩

/-- Precisely the monomial and durability selected by a proof of IsGood
for the capped experiment. -/
structure Chosen (k h : ℕ) (Q : Multilinear ι) (life : ι → ℕ)
    (S : Finset ι) (D : ℕ) : Prop where
  monomial : S ∈ Q.monomials
  value : D = durability k (cap h life) S
  top : score k (cap h life) S = bestScore k Q (cap h life)
  good : #S < D+k

theorem good_iff : IsGood k Q (cap h lives) ↔ ∃ S D, Chosen k h Q lives S D := by
  constructor
  · rintro ⟨s,hs,top,ok⟩
    exact ⟨s,_,hs,rfl,top,ok⟩
  · rintro ⟨s,d,p⟩
    exact ⟨s,p.monomial,p.top,p.value ▸ p.good⟩

theorem Chosen.limits (p : Chosen k h Q lives S D) :
    D ≤ durability k lives S ∧ D ≤ k*h := by
  rw [p.value, capped]
  exact ⟨min_le_left _ _,min_le_right _ _⟩

theorem Chosen.allScores (p : Chosen k h Q lives S D) (ht : T ∈ Q.monomials) :
    #T + min (durability k lives T) (k*h) < 2*D+k := by
  have cmp : score k (cap h lives) T ≤ score k (cap h lives) S := by
    rw [p.top]
    exact le_sup ht
  rw [score, score, ← p.value, capped] at cmp
  have := p.good
  omega

/-- The chosen guess has a derivative coming from the same monomial
even before capping. -/
theorem Chosen.rawHit (p : Chosen k h Q lives S D) (b : ℕ) :
    ∃ W ∈ candidates k (after b lives) (D-k*b), W ⊆ S :=
  ⟨_,filter_mem_candidates p.limits.1 b,filter_subset _ _⟩

/-- Paper's strict derivative-degree test, including b=0. -/
theorem Chosen.rawDegree (p : Chosen k h Q lives S D) (ht : T ∈ Q.monomials)
    (hw : W ∈ candidates k (after b lives) (D-k*b)) (sub : W ⊆ T) :
    #T - #W < 2*(k*b)+k ∧ (0 < b → #T - #W ≤ 3*(k*b)) := by
  have := p.allScores ht
  have := p.limits.2
  obtain ⟨hw',ht'⟩ := le_of_mem_candidates hw sub
  have := card_le_card sub
  constructor
  · omega
  · intro hb
    have := Nat.le_mul_of_pos_right k hb
    omega

/-- The uncapped largest guess may change. Nevertheless the selected
guess belongs to the uncapped integer window and its shifted version. -/
theorem Chosen.rawWindow (p : Chosen k h Q lives S D) (hb : 0 < b) (ht : T ∈ Q.monomials)
    (d' : ℕ) (hw : W ∈ candidates k (after b lives) (d'-k*b)) (sub : W ⊆ T) :
    d' < D+2*(k*b) ∧ d'-k*b < D-k*b+2*(k*b) := by
  have := p.allScores ht
  have := p.limits.2
  obtain ⟨hw',ht'⟩ := le_of_mem_candidates hw sub
  have := card_le_card sub
  have := Nat.le_mul_of_pos_right k hb
  omega

theorem Chosen.last (p : Chosen k 0 Q lives S D) (ht : T ∈ Q.monomials) : #T < k := by
  have p1 := p.allScores ht
  have p2 := p.limits.2
  rw [Nat.mul_zero] at p2
  omega

/-- Before the cut, the two candidate families coincide at the selected guess. -/
theorem Chosen.before (p : Chosen k h Q lives S D) (hb : b < h) :
    candidates k (after b (cap h lives)) (D-k*b) = candidates k (after b lives) (D-k*b) := by
  have eq : after b (cap h lives) = cap (h-b) (after b lives) := by
    funext i
    simp only [cap, after]
    omega
  have avail : D - k*b ≤ k * (h-b) := by
    rw [Nat.mul_sub]
    exact Nat.sub_le_sub_right p.limits.2 _
  ext W
  rw [eq, mem_candidates, mem_candidates, capped, le_min_iff]
  constructor
  · rintro ⟨pos,low,_⟩
    exact ⟨fun i hi => (pos i hi).trans_le (min_le_left _ _),low⟩
  · rintro ⟨pos,low⟩
    exact ⟨fun i hi => lt_min_iff.mpr ⟨pos i hi,Nat.sub_pos_of_lt hb⟩,low,avail⟩

/-- At and beyond the cut all surviving subsets qualify in the raw experiment. -/
theorem Chosen.tail (p : Chosen k h Q lives S D) (hb : h ≤ b) :
    W ∈ candidates k (after b lives) (D-k*b) ↔ ∀ i ∈ W, b < lives i := by
  have le := p.limits.2.trans (Nat.mul_le_mul_left k hb)
  simp [mem_candidates, Nat.sub_eq_zero_of_le le, after]

/-- One rational coefficient vector preserves the zero and one tests
of *all* subsums of an arbitrary finite coefficient vector at once. -/
theorem project {E I : Type} [Field E] [CharZero E] [Fintype I] (c : I → E) :
    ∃ r : I → ℚ, ∀ (A : Finset I) (z : Bool),
      ((∑ i ∈ A, r i) = if z then 1 else 0) ↔
      ((∑ i ∈ A, c i) = if z then 1 else 0) := by
  classical
  let v : Option (Finset I × Bool) → E
    | none => 1
    | some (A,z) => (∑ i ∈ A, c i) - (if z then 1 else 0)
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun i : {j // v j ≠ 0} => v i.val) (fun i => i.property)
  have same (i : Option (Finset I × Bool)) : f (v i) = 0 ↔ v i = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [h,map_zero]⟩
    by_contra hn
    exact hf ⟨i,hn⟩ h
  have denom : f 1 ≠ 0 := fun h => one_ne_zero ((same none).mp h)
  refine ⟨fun i => f (c i) / f 1, fun A z => ?_⟩
  rw [← Finset.sum_div, div_eq_iff denom]
  have e := same (some (A,z))
  cases z <;> simpa [v, map_sub, sub_eq_zero] using e

/-- The two active-block coefficients must coincide once each block
can be activated separately over the same cube point of value one. -/
theorem forced {E : Type} [Field E] (u v oneval origin : E)
    (left : oneval + u = 0) (right : oneval + v = 0) (both : origin + (u+v) = 0) :
    u = v ∧ origin = oneval + oneval := by
  have eu : u = -oneval := add_left_cancel (left.trans (add_neg_cancel oneval).symm)
  have ev : v = -oneval := add_left_cancel (right.trans (add_neg_cancel oneval).symm)
  rw [eu,ev,← neg_add] at both
  exact ⟨eu.trans ev.symm,sub_eq_zero.mp (by rwa [sub_eq_add_neg])⟩

theorem widths (k : ℕ) (large : 5 ≤ k) :
    let a := 2*k-1
    let b := 2*k-2
    a + k = 3*k-1 ∧ b + k = 3*k-2 ∧ b+(k+2) = 3*k ∧
    a < k+k ∧ b < (k+2)+k ∧ k+2 ≤ 2*k ∧ b-(k+2) = k-4 ∧ a ≤ 7*k := by
  dsimp
  omega

def combine (a b : ℕ) : ℕ := 2^a + 2^b - 1

theorem split_counts :
    9+min 5 5 > 8+min 7 5 ∧ 9+5 < 8+7 ∧
    9 < min 5 5 + 5 ∧ 8 < 7 + 5 ∧
    combine 9 8 = 767 ∧ 2^17 * combine 0 0 = 131072 ∧
    2^7 * combine 9 1 = 65664 ∧ 513 * 131072 = 1024 * 65664 := by decide

#print axioms capped
#print axioms paper_candidates
#print axioms good_iff
#print axioms Chosen.limits
#print axioms Chosen.allScores
#print axioms Chosen.rawHit
#print axioms Chosen.rawDegree
#print axioms Chosen.rawWindow
#print axioms Chosen.last
#print axioms Chosen.before
#print axioms Chosen.tail
#print axioms project
#print axioms forced
#print axioms widths
#print axioms split_counts

end Witness209
