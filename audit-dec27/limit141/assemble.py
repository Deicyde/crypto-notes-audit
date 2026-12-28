"""Reproduce the two CC0 adaptations using just the indicated pinned source texts."""
from pathlib import Path
import sys
paper=Path(sys.argv[1]) / "notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP"
out=Path(sys.argv[2])

def lines(name,i,j):
    return ''.join((paper/(name+'.lean')).read_text().splitlines(True)[i-1:j])

def replace(text,old,new,n=1):
    if text.count(old)!=n:
        raise RuntimeError((old,n,text.count(old)))
    return text.replace(old,new)

def transform(text,steps):
    for args in steps:
        text=replace(text,*args)
    return text

# The original permutation argument needs b only where it requests the p table.
covered=transform(lines('AffineCase',195,239),[
    ('theorem affine_case','theorem covered'),
    ('(small_prime : p ≤ d)','(small_prime : p ≤ b)'),
    ('StableFor d (groupLevel d r)','StableFor b (groupLevel d r)')])
(out/'Covered.lean').write_text("""import TractableCSP.AffineCase

/-!
CC0 1.0 adaptation of Note 141, AffineCase.lean lines 195–239.
The size parameter d controls the level and the test bound b covers p.
The proof body is verbatim. See assemble.py.
-/

noncomputable section
namespace TractableCSP.BinaryLimit
open Finset Function Classical AffineCase
variable {ℓ d b r p : ℕ} {S : Type} [Alg ℓ S]

"""+covered+"""
#print axioms covered
end TractableCSP.BinaryLimit
""")

# b is threaded through the same minimality measure. Binary arity is an
# invariant of each recursive call, including the instance of unary maps.
ind=transform(lines('Induction',28,155),[
    ('(d h k : ℕ)','(d b h k : ℕ)',2),
    ('ℓ d r h k','ℓ d b r h k',3),
    ('LevelSuffices ℓ d r h (','LevelSuffices ℓ d b r h ('),
    ('Counterexample d ','Counterexample d b ',7),
    ('StableFor d ','StableFor b ',5),
    ('Shrinks d k','Shrinks b k'),
    ('    (arity : 2 ≤ r) (level :', '''    (domain : 2 ≤ d) (covers : ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → p ≤ b)
    (binary : r ≤ 2) (arity : 2 ≤ r) (level :'''),
    ('  have two_le := family.stable.two_le\n',''),
    ('⟨_, p, small_prime, affine⟩','⟨_, p, -, affine⟩'),
    ('    refine affine_case arity counter.small affine small_prime (fun u => ?_) (family.lower (by omega))',
     '''    suffices allInv : ∀ v, Invertibility S (A v) by
      by_cases tested : p ≤ b
      · exact covered arity counter.small affine tested allInv (family.lower (by omega))
      · have large : d < p ^ 2 := lt_of_not_ge fun le => tested (covers p affine.prime le)
        exact omitted binary counter.small affine large allInv family subdirect (by omega)
    intro u'''),
    ('theorem levelSuffices (arity', '''theorem levelSuffices (domain : 2 ≤ d) (covers : ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → p ≤ b)
    (binary : r ≤ 2) (arity'''),
    (' ih arity le_rfl',' ih domain covers binary arity le_rfl'),
    ('/-- **Theorem 5.2.**','/-- **Binary adaptation of Theorem 5.2.**'),
    ('theorem multisorted_theorem [∀ v, Finite (A v)] (arity', '''theorem multisorted_theorem [∀ v, Finite (A v)] (domain : 2 ≤ d)
    (covers : ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → p ≤ b) (binary : r ≤ 2) (arity'''),
    ('levelSuffices arity (listLength','levelSuffices domain covers binary arity (listLength'),
    ('Nat.zero_lt_of_lt family.stable.two_le','Nat.zero_lt_of_lt domain')])
main=transform(lines('Main',25,34),[
    ('{ℓ d r k : ℕ}','{ℓ d b r k : ℕ}'),
    ('(two_le_d : 2 ≤ d) (two_le_r : 2 ≤ r)','''(two_le_d : 2 ≤ d)
    (two_le_b : 2 ≤ b) (covers : ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → p ≤ b) (binary : r ≤ 2) (two_le_r : 2 ≤ r)'''),
    ('Accepts k d I','Accepts k b I'),
    ('R.hasSolution two_le_d','R.hasSolution two_le_b'),
    ('multisorted_theorem two_le_r','multisorted_theorem two_le_d covers binary two_le_r'),
    ('(·.accepts k d)','(·.accepts k b)')])
(out/'Proof.lean').write_text("""import Terminal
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

"""+ind+"""
section
variable {D : Type} [Fintype D] [Nonempty D] {Γ : ConstraintLanguage D}

"""+main+"""
end

"""+lines('Main',45,49)+"""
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
""")
