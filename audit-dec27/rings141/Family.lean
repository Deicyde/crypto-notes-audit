import Native
import Projection
import TractableCSP.Statements

namespace TractableCSP.Audit141
open Finset

/-- The coefficient test can be infinite. Its choice is fixed before the instance. -/
abbrev Rings := ∀ (R : Type) [CommRing R], Prop

def Covers (S : Rings) (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ d → ∃ (R : Type) (_inst : CommRing R), S R ∧ ¬ IsUnit (p : R)

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] {Γ : ConstraintLanguage D}

def Survives (S : Rings) (k : ℕ) (I : Instance Γ V) : Prop :=
  SomethingSurvives (partialSolutions k I) fun Z z =>
    ∀ (R : Type) [CommRing R], S R → Extendable R k Z z

theorem fixed (S : Rings) (k : ℕ) (I : Instance Γ V) :
    Survives S k I ↔
      ∃ Z ⊆ partialSolutions k I, Z.Nonempty ∧ ∀ z ∈ Z,
        ∀ (R : Type) [CommRing R], S R → Extendable R k Z z :=
  somethingSurvives_iff fun sub passes R _ mem => (passes R mem).mono sub

theorem transfer {R : Type} [CommRing R] {k : ℕ} {Z : Set (Partial V D)} {z : Partial V D}
    {p : ℕ} [Fact p.Prime] (nonunit : ¬ IsUnit (p : R)) (h : Extendable R k Z z) :
    Extendable (ZMod p) k Z z := by
  obtain ⟨f, one⟩ := projection R nonunit
  obtain ⟨μ, marg, supp, mass, others⟩ := h
  refine ⟨fun y => f (μ y), fun y v small free => ?_, fun y size outside => ?_, ?_,
    fun y same diff => ?_⟩
  · rw [← map_sum, marg y v small free]
  · rw [supp y size outside, map_zero]
  · rw [mass, one]
  · rw [others y same diff, map_zero]

theorem sufficient {d k : ℕ} {S : Rings} {I : Instance Γ V} (cover : Covers S d)
    (pass : Survives S k I) : Accepts k d I := by
  obtain ⟨Z, sub, ne, all⟩ := (fixed S k I).1 pass
  refine accepts_iff_exists_family.2 ⟨Z, sub, ne, fun z hz p prime small => ?_⟩
  obtain ⟨R, inst, mem, proper⟩ := cover p prime small
  have fact : Fact p.Prime := ⟨prime⟩
  exact transfer proper (all z hz R mem)

theorem solution (S : Rings) (k : ℕ) {I : Instance Γ V} (solves : HasSolution I) :
    Survives S k I := by
  obtain ⟨Z, sub, ne, all⟩ := cohomologicalAccepts_iff_exists_family.1
    (solves.cohomologicalAccepts k)
  exact (fixed S k I).2 ⟨Z,sub,ne,fun z hz _ _ _ => (all z hz).2.of_int⟩

def Works (S : Rings) (d r k : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (L : ConstraintLanguage A), TractableWithin d r L →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (I : Instance L U), Survives S k I ↔ HasSolution I

theorem necessary {d r k : ℕ} (hr : 3 ≤ r) (S : Rings) (works : Works S d r k) :
    Covers S d := by
  intro p hp le
  have fact : Fact p.Prime := ⟨hp⟩
  by_contra miss
  have all (R : Type) [inst : CommRing R] (mem : S R) : IsUnit (p : R) :=
    Classical.byContradiction fun h => miss ⟨R,inst,mem,h⟩
  obtain ⟨n, I, no, pass, _⟩ := one_instance (p := p) k
  have scope : TractableWithin d r (allEquations p) :=
    ⟨by rw [ZMod.card]; exact le, fun _ => hr, allEquations_tractable p⟩
  obtain ⟨Z, sub, ne, witnesses⟩ := (unit_iff p k I).1 pass
  refine no ((works _ _ scope _ I).1 ((fixed S k I).2 ⟨Z, sub, ne, ?_⟩))
  exact fun z hz R _ mem => witnesses z hz R (all R mem)

theorem criterion {d r k : ℕ} (hr : 3 ≤ r) (upstream : CorrectAt d r k) (S : Rings) :
    Works S d r k ↔ Covers S d := by
  refine ⟨necessary hr S, ?_⟩
  intro cover A _ _ L h U _ _ I
  exact ⟨fun pass => (upstream A L h U I).1 (sufficient cover pass), solution S k⟩

theorem eventually (upstream : MainTheorem) {d r : ℕ} (hd : 2 ≤ d) (hr : 3 ≤ r) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ S : Rings, Works S d r k ↔ Covers S d := by
  obtain ⟨k₀, h⟩ := upstream d r hd (by omega)
  exact ⟨k₀, fun k le S => criterion hr (h k le) S⟩

#print axioms fixed
#print axioms transfer
#print axioms sufficient
#print axioms solution
#print axioms necessary
#print axioms criterion
#print axioms eventually
end TractableCSP.Audit141
