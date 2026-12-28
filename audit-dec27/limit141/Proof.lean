import Terminal
import Covered
import TractableCSP.TaylorAlgebras
import TractableCSP.Votes
import TractableCSP.UnaryPolymorphism
import TractableCSP.Induction.Retraction
import TractableCSP.Languages
import TractableCSP.Statements
import TractableCSP.Siggers

/-!
CC0 1.0 adaptation of Note 141, Induction.lean lines 28–155 and
Main.lean lines 25–34, 45–49. See assemble.py for the complete changes.
The new large-prime alternative is proved in Terminal.lean and Glue.lean.
-/

noncomputable section
namespace TractableCSP.BinaryLimit
open Finset

/-- A counterexample: its domains are Taylor algebras of a height below h, and it has a stable family of level k, but no
solution. -/
structure Counterexample {ℓ r : ℕ} {V : Type} {A : V → Type} [∀ v, Alg ℓ (A v)] (d b h k : ℕ) (I : Multisorted r A) :
    Prop where
  taylor : ∀ v, TaylorAlg (A v)
  small : ∀ v, Nat.card (A v) ≤ d
  low : height d A < h
  family : ∃ Z, StableFor b k I Z
  unsolvable : ¬ I.Solvable

/-- The claim of the induction: below the height h, the level k is enough. -/
def LevelSuffices (ℓ d b r h k : ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (A : V → Type) [∀ v, Alg ℓ (A v)] [∀ v, Finite (A v)] (I : Multisorted r A),
    ¬ Counterexample d b h k I

variable {ℓ d b r h k : ℕ} {V : Type} [Fintype V] {A : V → Type} [∀ v, Alg ℓ (A v)] {I : Multisorted r A}

/-- A counterexample in which the total size of the domains is minimal. -/
structure MinimalCounterexample (d b h k : ℕ) (I : Multisorted r A) : Prop extends Counterexample d b h k I where
  minimal : ∀ (B : V → Type) [∀ v, Alg ℓ (B v)] [∀ v, Finite (B v)] (J : Multisorted r B),
    ∑ v, Nat.card (B v) < ∑ v, Nat.card (A v) → ¬ Counterexample d b h k J

namespace MinimalCounterexample
variable [∀ v, Finite (A v)]

/-- No domain can shrink, if the level is kept and no solution is gained. -/
theorem not_smaller (counter : MinimalCounterexample d b h k I) {B : V → Type} [∀ v, Alg ℓ (B v)] [∀ v, Finite (B v)]
    (J : Multisorted r B) (taylor : ∀ v, TaylorAlg (B v)) (earlier : ∀ v, NoLater (B v) (A v))
    (family : ∃ Z, StableFor b k J Z) (sound : J.Solvable → I.Solvable) (v : V) : ¬ Nat.card (B v) < Nat.card (A v) :=
  fun smaller => counter.minimal B J (sum_lt_sum (fun v _ => (earlier v).card_le) ⟨v, mem_univ v, smaller⟩)
    ⟨taylor, fun v => (earlier v).card_le.trans (counter.small v), (height_le earlier).trans_lt counter.low, family,
      mt sound counter.unsolvable⟩

/-- **Step 1: there is a subdirect stable family.** -/
theorem subdirect_family (counter : MinimalCounterexample d b h k I) (level : 1 ≤ k) :
    ∃ Z, StableFor b k I Z ∧ Subdirect Z := by
  obtain ⟨Z, family, closed⟩ := counter.family.choose_spec.exists_closed
  -- The restriction to the subalgebras Z_v is again a counterexample, so by minimality Z_v = A_v.
  let values (v : V) : Subalg (A v) := .of {a | ∃ z ∈ Z {v}, z v = a} fun a occurs => by
    choose z mem value using occurs
    exact ⟨w z, closed _ z mem, by simp [value]⟩
  refine ⟨Z, family, closed, fun v a => ?_⟩
  by_contra missing
  exact counter.not_smaller (I.restrict values) (fun v => (counter.taylor v).subalg _) (fun v => (values v).noLater)
    (family.restrict level fun v z mem => ⟨z, mem, rfl⟩) .of_restrict v (Finite.card_subtype_lt missing)

/-- **Step 2: every unary polymorphism is injective.** -/
theorem unary_injective (counter : MinimalCounterexample d b h k I) {f : ∀ v, A v → A v} (preserved : I.PreservedBy f)
    (v : V) : Function.Injective (f v) := by
  obtain ⟨Z, family⟩ := counter.family
  -- The image of the instance under e = f^(d!) is again a counterexample, so by minimality e is the identity.
  let e (v : V) : Retraction (A v) := ⟨(f v)^[d.factorial], iterate_factorial_idem (counter.small v) (f v)⟩
  have preserved : I.PreservedBy fun v => (e v).map := preserved.iterate _
  have identity (a : A v) : (f v)^[d.factorial] a = a := by
    by_contra moved
    exact counter.not_smaller (I.retract preserved) (fun v => (e v).taylor (counter.taylor v)) (fun v => (e v).noLater)
      ⟨_, family.retract preserved⟩ (fun ⟨_, solves⟩ => ⟨_, solves⟩) v (Finite.card_subtype_lt moved)
  intro a b same
  rw [← identity a, iterate_factorial_eq, same, ← iterate_factorial_eq, identity b]

/-- **Step 3: there is a solution,** if the level k, which is N lower, is enough without the largest algebra. -/
theorem solvable (counter : MinimalCounterexample d b (h + 1) (k + voteArity d ℓ) I) (ih : LevelSuffices ℓ d b r h k)
    (domain : 2 ≤ d) (covers : ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → p ≤ b)
    (binary : r ≤ 2) (arity : 2 ≤ r) (level : groupLevel d r + h * voteArity d ℓ ≤ k) : I.Solvable := by
  have r_le_K : r ≤ groupLevel d r := Nat.le_mul_of_pos_right r (by positivity)
  have three_d_le_N : 3 * d ≤ voteArity d ℓ := le_max_right _ _
  obtain ⟨Z, family, subdirect⟩ := counter.subdirect_family (by omega)
  by_cases singletons : ∀ v, Subsingleton (A v)
  · exact family.solvable_of_subsingleton (by omega)
  -- Let A top be a largest domain.
  obtain ⟨top, _, largest⟩ : ∃ top, Nontrivial (A top) ∧ ∀ v, Nat.card (A v) ≤ Nat.card (A top) := by
    simp only [not_forall, not_subsingleton_iff_nontrivial, ← Finite.one_lt_card_iff_nontrivial] at singletons ⊢
    obtain ⟨v, two⟩ := singletons
    obtain ⟨top, -, largest⟩ := exists_max_image univ (fun v => Nat.card (A v)) ⟨v, mem_univ v⟩
    exact ⟨top, two.trans_le (largest v (mem_univ v)), fun v => largest v (mem_univ v)⟩
  have lower {V' : Type} (σ : V' → V) C proper :=
    (height_lt largest (counter.small top) σ C proper).trans_le (Nat.le_of_lt_succ counter.low)
  have h_pos : 0 < h := Nat.zero_lt_of_lt (lower Empty.elim nofun nofun)
  have N_le : voteArity d ℓ ≤ h * voteArity d ℓ := Nat.le_mul_of_pos_left _ h_pos
  -- The induction hypothesis solves the instances whose domains are subalgebras of ours and differ from A top.
  have solve {V' : Type} [Finite V'] (σ : V' → V) (C : ∀ u, Subalg (A (σ u))) (J : Multisorted r fun u => C u)
      (proper : ∀ u, HasQuotient (A (σ u)) (A top) → C u ≠ ⊤) (family : ∃ Z, StableFor b k J Z) :
      J.Solvable :=
    by_contra fun unsolvable => ih V' _ J ⟨fun u => (counter.taylor _).subalg _,
      fun u => (C u).noLater.card_le.trans (counter.small _), lower σ C proper, family, unsolvable⟩
  have vote {P : V → Prop} (applies : ∀ v, HasQuotient (A v) (A top) → P v) : Shrinks b k Z P → I.Solvable :=
    fun ⟨C, proper, Z', stable, sub, within⟩ => .of_restrict <| solve id C (I.restrict C) (fun v h => proper v (applies v h))
      ((family.subfamily stable sub).restrict (by omega) fun v => within v (mem_univ v))
  obtain ⟨X, _, t, few, absorbing⟩ | ⟨S, _, _, _, quotient, complete | ⟨_, p, -, affine⟩⟩ :=
    three_cases (A top) (counter.taylor top) (counter.small top)
  · -- (a) An absorbing subalgebra.
    exact vote (fun v copy => copy.hasAbsorbing absorbing) (shrinks_of_absorbing family.stable subdirect (by omega) t few)
  · -- (b) A subdirectly complete quotient.
    have := quotient.card_le.trans (counter.small top)
    exact vote (fun v copy => copy.trans quotient)
      (shrinks_of_complete family.stable subdirect (by omega) complete (by omega))
  · -- (c) A p-affine quotient S.
    suffices allInv : ∀ v, Invertibility S (A v) by
      by_cases tested : p ≤ b
      · exact covered arity counter.small affine tested allInv (family.lower (by omega))
      · have large : d < p ^ 2 := lt_of_not_ge fun le => tested (covers p affine.prime le)
        exact omitted binary counter.small affine large allInv family subdirect (by omega)
    intro u
    -- If a term were invertible on S but not on a domain, then Maróti's instance would contradict Step 2.
    by_contra fails
    obtain ⟨C, proper, family', collapses⟩ := smaller_instance (k := k) (family.lower (by omega)) subdirect (by omega) fails
    obtain ⟨f, preserved, not_injective⟩ :=
      collapses (solve Sigma.fst C _ (fun e copy => proper e (copy.trans quotient)) family')
    exact not_injective (counter.unary_injective preserved u)

end MinimalCounterexample

/-- Each algebra in the list raises the level by N. -/
theorem levelSuffices (domain : 2 ≤ d) (covers : ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → p ≤ b)
    (binary : r ≤ 2) (arity : 2 ≤ r) (h : ℕ) : LevelSuffices ℓ d b r h (groupLevel d r + h * voteArity d ℓ) := by
  induction h with
  | zero => exact fun _ _ _ _ _ _ counter => Nat.not_lt_zero _ counter.low
  | succ h ih =>
    rw [add_one_mul, ← add_assoc]
    intro V _ A _ _ I counter
    have := Fintype.ofFinite V
    induction total : ∑ v, Nat.card (A v) using Nat.strong_induction_on generalizing A with | _ n smaller
    exact counter.unsolvable <| MinimalCounterexample.solvable
      ⟨counter, fun B _ _ J lt counter => smaller _ (total ▸ lt) B J counter rfl⟩ ih domain covers binary arity le_rfl

/-- The paper's K + M N. -/
def levelFor (ℓ d r : ℕ) : ℕ := groupLevel d r + listLength d ℓ * voteArity d ℓ

/-- **Binary adaptation of Theorem 5.2.** An instance whose domains are Taylor algebras has a solution if it has a stable family of the level
K + M N. -/
theorem multisorted_theorem [∀ v, Finite (A v)] (domain : 2 ≤ d)
    (covers : ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → p ≤ b) (binary : r ≤ 2) (arity : 2 ≤ r) (taylor : ∀ v, TaylorAlg (A v))
    (small : ∀ v, Nat.card (A v) ≤ d) {Z : Family A} (family : StableFor b (levelFor ℓ d r) I Z) : I.Solvable :=
  by_contra fun unsolvable => levelSuffices domain covers binary arity (listLength d ℓ) V A I
    ⟨taylor, small, height_lt_listLength (Nat.zero_lt_of_lt domain), ⟨Z, family⟩, unsolvable⟩

section
variable {D : Type} [Fintype D] [Nonempty D] {Γ : ConstraintLanguage D}

theorem correct_of_taylor {ℓ d b r k : ℕ} {w₀ : (Fin ℓ → D) → D} (two_le_d : 2 ≤ d)
    (two_le_b : 2 ≤ b) (covers : ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → p ≤ b) (binary : r ≤ 2) (two_le_r : 2 ≤ r)
    (small : Fintype.card D ≤ d) (arity : ∀ i, Γ.arity i ≤ r) (polymorphism : IsPolymorphism Γ w₀) (taylor : IsTaylor w₀)
    (level : levelFor ℓ d r ≤ k) {V : Type} [Fintype V] [DecidableEq V] (I : Instance Γ V) :
    Accepts k b I ↔ HasSolution I := by
  -- The polymorphism makes a part A of the domain a Taylor algebra.
  obtain ⟨A, _, _, ⟨R⟩⟩ := exists_taylorRetract polymorphism taylor
  have small : Nat.card A ≤ d := (Finite.card_le_of_embedding R.val).trans (by simpa using small)
  -- The survivors give a stable family over A, and the induction turns that into a solution.
  exact ⟨R.hasSolution two_le_b arity fun _ _ family =>
    multisorted_theorem two_le_d covers binary two_le_r (fun _ => R.taylor) (fun _ => small) (family.lower level), (·.accepts k b)⟩

end

/-- For the arity 4, the level K + M N is the bound of Remark 5.3. -/
theorem levelFor_four (d r : ℕ) : levelFor 4 d r = levelBound d r := by
  have votes : voteArity d 4 = 4 ^ d := max_eq_left (by induction d <;> grind [Nat.one_le_pow])
  rw [levelFor, votes, listLength, mul_right_comm, ← mul_pow]
  rfl

/-- Theorem 1.2 for binary languages with a separate prime cutoff.
Only coverage of the primes with p² ≤ d is required, besides b ≥ 2. -/
theorem prime_coverage (d b k : ℕ) (domain : 2 ≤ d) (test : 2 ≤ b)
    (covers : ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → p ≤ b) (level : levelBound d 2 ≤ k)
    (D : Type) [Fintype D] [Nonempty D] (Γ : ConstraintLanguage D)
    (within : TractableWithin d 2 Γ) (V : Type) [Fintype V] [DecidableEq V] (I : Instance Γ V) :
    Accepts k b I ↔ HasSolution I := by
  obtain ⟨small, arity, tractable⟩ := within
  obtain ⟨s, polymorphism, taylor⟩ := tractable.exists_arity_four
  exact correct_of_taylor domain test covers le_rfl le_rfl small arity polymorphism taylor
    (levelFor_four d 2 ▸ level) I

/-- The original numerical level with the square-root cutoff. -/
theorem binary_bound (d : ℕ) (domain : 2 ≤ d) (k : ℕ) (level : levelBound d 2 ≤ k)
    (D : Type) [Fintype D] [Nonempty D] (Γ : ConstraintLanguage D)
    (within : TractableWithin d 2 Γ) (V : Type) [Fintype V] [DecidableEq V] (I : Instance Γ V) :
    Accepts k (max 2 d.sqrt) I ↔ HasSolution I :=
  prime_coverage d _ k domain (le_max_left _ _) (fun _ _ hp => le_max_of_le_right (Nat.le_sqrt'.2 hp))
    level D Γ within V I

/-- The same fixing and deletion rules with the list of test primes replaced by a predicate. -/
def Selected {D V : Type} [Fintype D] [Fintype V] [DecidableEq V] {Γ : ConstraintLanguage D}
    (P : ℕ → Prop) (k : ℕ) (I : Instance Γ V) : Prop :=
  SomethingSurvives (partialSolutions k I) fun Z z =>
    ∀ p, p.Prime → P p → Extendable (ZMod p) k Z z

theorem selected_iff {D V : Type} [Fintype D] [Fintype V] [DecidableEq V]
    {Γ : ConstraintLanguage D} {P : ℕ → Prop} {I : Instance Γ V} :
    Selected P k I ↔ ∃ Z ⊆ partialSolutions k I, Z.Nonempty ∧
      ∀ z ∈ Z, ∀ p, p.Prime → P p → Extendable (ZMod p) k Z z :=
  somethingSurvives_iff fun sub passes p prime chosen => (passes p prime chosen).mono sub

/-- For d ≥ 4 covering the small primes already guarantees a nonempty list.
There is no upper bound on the other primes selected. -/
theorem selected_binary (d : ℕ) (four : 4 ≤ d) (P : ℕ → Prop)
    (covers : ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → P p) (k : ℕ) (level : levelBound d 2 ≤ k)
    (D : Type) [Fintype D] [Nonempty D] (Γ : ConstraintLanguage D)
    (within : TractableWithin d 2 Γ) (V : Type) [Fintype V] [DecidableEq V] (I : Instance Γ V) :
    Selected P k I ↔ HasSolution I := by
  constructor
  · intro accepted
    obtain ⟨Z, sub, nonempty, passes⟩ := selected_iff.mp accepted
    have two : 2 ≤ Nat.sqrt d := Nat.le_sqrt'.2 four
    apply (prime_coverage d d.sqrt k (by omega) two (fun _ _ => Nat.le_sqrt'.2) level D Γ within V I).mp
    exact accepts_iff_exists_family.mpr ⟨Z, sub, nonempty, fun z hz p prime le =>
      passes z hz p prime (covers p prime (Nat.le_sqrt'.1 le))⟩
  · intro solution
    obtain ⟨Z, sub, nonempty, passes⟩ := cohomologicalAccepts_iff_exists_family.mp
      (solution.cohomologicalAccepts k)
    exact selected_iff.mpr ⟨Z, sub, nonempty, fun z hz _ _ _ => (passes z hz).2.of_int⟩

#print axioms MinimalCounterexample.not_smaller
#print axioms MinimalCounterexample.subdirect_family
#print axioms MinimalCounterexample.unary_injective
#print axioms MinimalCounterexample.solvable
#print axioms levelSuffices
#print axioms multisorted_theorem
#print axioms correct_of_taylor
#print axioms levelFor_four
#print axioms prime_coverage
#print axioms binary_bound
#print axioms selected_iff
#print axioms selected_binary

end TractableCSP.BinaryLimit
