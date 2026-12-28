import TractableCSP.Algorithm
import TractableCSP.LichterPago.Statements
import TractableCSP.LichterPago.LocalDistributions

/- Derived from anthropics/crypto-notes, note 141, under CC0 1.0.
   Examples.lean 92–103 supplies the language and Taylor proof below.
   The conditioning argument adapts LocalDistributions.lean 86–91 and
   103–140 but works directly on joint local rows, without finiteness of Λ. -/

noncomputable section
namespace TractableCSP.Audit141
open Finset Classical LichterPago

section Conditioning

variable {V D Λ : Type} [Fintype V] [DecidableEq V] [Fintype D] [CommRing Λ] {k : ℕ}

/-- At half the row level, each supported target whose count is a unit
    passes the actual fixing test against the entire restricted support. -/
theorem condition_any (L : LocalDistributions (2 * k) V D)
    {z : Partial V D} (size : #(vars z) ≤ k) (unit : IsUnit (L.count z : Λ)) :
    Extendable Λ k {y ∈ L.support | #(vars y) ≤ k} z := by
  obtain ⟨c, inverse⟩ := unit.exists_left_inv
  refine ⟨fun y => ∑ i, if Contains (L.row (vars y ∪ vars z) i) y then
    (if Contains (L.row (vars y ∪ vars z) i) z then c else 0) else 0, ?_, ?_, ?_, ?_⟩
  · intro y v room free
    have big : #(insert v (vars y ∪ vars z)) ≤ 2 * k := by
      have := card_union_le (vars y) (vars z)
      exact (card_insert_le _ _).trans (by omega)
    obtain ⟨σ, agree⟩ := L.fit (subset_insert v (vars y ∪ vars z)) big
    simp only [vars_assign, Finset.insert_union]
    refine (FitTogether.sum (fun i => fitTogether_single (L.row (insert v (vars y ∪ vars z)) i)
      (if Contains (L.row (insert v (vars y ∪ vars z)) i) z then c else 0)) y v room free).trans ?_
    exact (σ.sum_comp _).symm.trans (sum_congr rfl fun i _ =>
      if_congr (contains_congr (y := y) ((agree i).mono subset_union_left))
        (if_congr (contains_congr (y := z) ((agree i).mono subset_union_right)) rfl rfl) rfl)
  · intro y small outside
    have big : #(vars y ∪ vars z) ≤ 2 * k := (card_union_le _ _).trans (by omega)
    obtain ⟨σ, agree⟩ := L.fit (W := vars y) subset_union_left big
    refine sum_eq_zero fun i _ => ite_eq_right fun hy => outside ⟨⟨by omega, σ.symm i, ?_⟩, small⟩
    exact (contains_congr (y := y) (agree (σ.symm i))).1 (by simpa using hy)
  · rw [Finset.union_idempotent, ← inverse, LocalDistributions.count, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : Contains (L.row (vars z) i) z <;> simp [h]
  · intro y same other
    refine sum_eq_zero fun i _ => ?_
    simp only [← ite_and]
    refine ite_eq_right fun ⟨has_y, has_z⟩ => other ?_
    exact (contains_iff.1 has_y).symm.trans
      ((congrArg (fun U => tupleOn U (L.row (vars y ∪ vars z) i)) same).trans (contains_iff.1 has_z))

end Conditioning

section Tests

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] {Γ : ConstraintLanguage D}

/-- The only change from Accepts is the family of coefficient rings tested
    at every target of every round. -/
def UnitAccepts (p k : ℕ) (I : Instance Γ V) : Prop :=
  SomethingSurvives (partialSolutions k I) fun Z z =>
    ∀ (Λ : Type) [CommRing Λ], IsUnit (p : Λ) → Extendable Λ k Z z

def OtherPrimesAccept (p k : ℕ) (I : Instance Γ V) : Prop :=
  SomethingSurvives (partialSolutions k I) fun Z z =>
    ∀ q : ℕ, q.Prime → p ≠ q → Extendable (ZMod q) k Z z

def OmitAccepts (p k d : ℕ) (I : Instance Γ V) : Prop :=
  SomethingSurvives (partialSolutions k I) fun Z z =>
    ∀ q : ℕ, q.Prime → q ≤ d → p ≠ q → Extendable (ZMod q) k Z z

theorem unit_iff (p k : ℕ) (I : Instance Γ V) :
    UnitAccepts p k I ↔
      ∃ Z ⊆ partialSolutions k I, Z.Nonempty ∧ ∀ z ∈ Z,
        ∀ (Λ : Type) [CommRing Λ], IsUnit (p : Λ) → Extendable Λ k Z z :=
  somethingSurvives_iff fun sub passes Λ _ unit => (passes Λ unit).mono sub

theorem others_iff (p k : ℕ) (I : Instance Γ V) :
    OtherPrimesAccept p k I ↔
      ∃ Z ⊆ partialSolutions k I, Z.Nonempty ∧ ∀ z ∈ Z,
        ∀ q : ℕ, q.Prime → p ≠ q → Extendable (ZMod q) k Z z :=
  somethingSurvives_iff fun sub passes q prime diff => (passes q prime diff).mono sub

theorem omit_iff (p k d : ℕ) (I : Instance Γ V) :
    OmitAccepts p k d I ↔
      ∃ Z ⊆ partialSolutions k I, Z.Nonempty ∧ ∀ z ∈ Z,
        ∀ q : ℕ, q.Prime → q ≤ d → p ≠ q → Extendable (ZMod q) k Z z :=
  somethingSurvives_iff fun sub passes q prime small diff => (passes q prime small diff).mono sub

theorem all_other_tests {p k : ℕ} {I : Instance Γ V} (hp : p.Prime) (accepts : UnitAccepts p k I) :
    OtherPrimesAccept p k I ∧ ∀ d : ℕ, OmitAccepts p k d I := by
  obtain ⟨Z, sub, ne, pass⟩ := (unit_iff p k I).1 accepts
  have wrong (z) (hz : z ∈ Z) (q : ℕ) (hq : q.Prime) (diff : p ≠ q) : Extendable (ZMod q) k Z z := by
    have : NeZero q := ⟨hq.ne_zero⟩
    exact pass z hz (ZMod q) ((ZMod.isUnit_iff_coprime p q).2 ((Nat.coprime_primes hp hq).2 diff))
  exact ⟨(others_iff p k I).2 ⟨Z, sub, ne, wrong⟩, fun d =>
    (omit_iff p k d I).2 ⟨Z, sub, ne, fun z hz q hq _ => wrong z hz q hq⟩⟩

end Tests

-- Begin CC0 excerpt from Examples.lean, lines 92–103.
/-- All the linear equations modulo p in three unknowns. -/
@[reducible] noncomputable def allEquations (p : ℕ) [NeZero p] : ConstraintLanguage (ZMod p) :=
  ⟨Fintype.card (Equation p), fun _ => 3, fun i => {x | Holds ((Fintype.equivFin _).symm i) x}⟩

theorem allEquations_tractable (p : ℕ) [NeZero p] : Tractable (allEquations p) := by
  refine ⟨3, fun x => x 0 - x 1 + x 2, fun i t solves => ?_, by decide, fun i => ?_⟩
  · simp only [Holds, Set.mem_ofPred_eq, Fin.sum_univ_three] at solves ⊢
    linear_combination solves 0 - solves 1 + solves 2
  · fin_cases i
    · exact ⟨![true, true, false], ![false, true, true], rfl, rfl, by simp⟩
    · exact ⟨![false, true, true], fun _ => false, rfl, rfl, by simp⟩
    · exact ⟨![false, true, true], ![true, true, false], rfl, rfl, by simp⟩
-- End excerpt.

#print axioms condition_any
#print axioms unit_iff
#print axioms others_iff
#print axioms omit_iff
#print axioms all_other_tests
#print axioms allEquations_tractable

end TractableCSP.Audit141
