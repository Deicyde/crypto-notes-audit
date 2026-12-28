import Proof

/-!
The upper bound for binary languages over a family of rings.
The two excerpts below are checked against the earlier sibling audit.
They use the standard definitions already imported by Proof.
-/

-- Begin Projection
namespace TractableCSP.Audit141
open scoped QuotientGroup

theorem pick (p : ℕ) [Fact p.Prime] {T : Type} [AddCommGroup T] [Module (ZMod p) T]
    (x : T) (h : x ≠ 0) : ∃ f : T →+ ZMod p, f x = 1 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (ZMod p) h
  exact ⟨l.toAddMonoidHom,hl⟩

theorem projection {p : ℕ} [Fact p.Prime] (R : Type) [CommRing R]
    (proper : ¬ IsUnit (p : R)) : ∃ f : R →+ ZMod p, f 1 = 1 := by
  let J := Ideal.span ({(p:R)} : Set R)
  have ne : J ≠ ⊤ := fun eq => proper (Ideal.span_singleton_eq_top.mp eq)
  let nt : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr ne
  have zero : (p : R ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J),Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let action : Module (ZMod p) (R ⧸ J) :=
    AddCommGroup.zmodModule (n := p) (fun x => by rw [nsmul_eq_mul,zero,zero_mul])
  obtain ⟨l, hl⟩ := pick p (1 : R ⧸ J) one_ne_zero
  exact ⟨l.comp (Ideal.Quotient.mk J).toAddMonoidHom, by change l (Ideal.Quotient.mk J 1) = 1;rw [map_one,hl]⟩

#print axioms pick
#print axioms projection
end TractableCSP.Audit141
-- End Projection

-- Begin Family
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
-- End Family

#print axioms fixed
#print axioms transfer
#print axioms sufficient
#print axioms solution

end TractableCSP.Audit141

namespace TractableCSP.BinaryLimit

/-- Every prime whose square fits in the domain bound is a nonunit
in at least one chosen ring. -/
def SquareCoverage (S : Audit141.Rings) (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → ∃ (R : Type) (_inst : CommRing R), S R ∧ ¬ IsUnit (p : R)

/-- The upper bound uses no assumption about the existence of lower-bound examples. -/
theorem rings_suffice {d k : ℕ} (four : 4 ≤ d) (level : levelBound d 2 ≤ k)
    (S : Audit141.Rings) (covered : SquareCoverage S d) : Audit141.Works S d 2 k := by
  have small : Audit141.Covers S d.sqrt := fun p prime le => covered p prime (Nat.le_sqrt'.mp le)
  have two : 2 ≤ d.sqrt := Nat.le_sqrt'.mpr four
  intro D _ _ Γ within V _ _ I
  have correct := prime_coverage d d.sqrt k (by omega) two (fun _ _ => Nat.le_sqrt'.mpr)
    level D Γ within V I
  exact ⟨fun h => correct.mp (Audit141.sufficient small h), Audit141.solution S k⟩

/-- For these rings a fixed prime p is a unit. -/
def atUnits (p : ℕ) (R : Type) [CommRing R] : Prop := IsUnit (p : R)

/-- The exact lower-bound premise used below. Its mathematical proof is
in binary141. It remains an explicit hypothesis in this Lean file. -/
def BinaryWitnesses (d k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ^ 2 ≤ d →
    ∃ (D : Type) (_f : Fintype D) (_n : Nonempty D) (Γ : ConstraintLanguage D),
      TractableWithin d 2 Γ ∧ ∃ (V : Type) (_v : Fintype V) (_e : DecidableEq V) (I : Instance Γ V),
        ¬ HasSolution I ∧ Audit141.Survives (atUnits p) k I

/-- Under the stated witness premise the lower bound applies at any level. -/
theorem rings_required {d k : ℕ} (witnesses : BinaryWitnesses d k)
    (S : Audit141.Rings) (works : Audit141.Works S d 2 k) : SquareCoverage S d := by
  intro p prime bound
  by_contra miss
  have unit (R : Type) [inst : CommRing R] (mem : S R) : IsUnit (p : R) :=
    Classical.byContradiction fun h => miss ⟨R, inst, mem, h⟩
  obtain ⟨D, _, _, Γ, within, V, _, _, I, no, pass⟩ := witnesses p prime bound
  obtain ⟨Z, sub, ne, passes⟩ := (Audit141.fixed _ k I).mp pass
  refine no ((works D Γ within V I).mp ((Audit141.fixed S k I).mpr ⟨Z, sub, ne, ?_⟩))
  exact fun z hz R _ mem => passes z hz R (unit R mem)

theorem rings_criterion {d k : ℕ} (four : 4 ≤ d) (level : levelBound d 2 ≤ k)
    (witnesses : BinaryWitnesses d k) (S : Audit141.Rings) :
    Audit141.Works S d 2 k ↔ SquareCoverage S d :=
  ⟨rings_required witnesses S, rings_suffice four level S⟩

#print axioms rings_suffice
#print axioms rings_required
#print axioms rings_criterion

end TractableCSP.BinaryLimit
