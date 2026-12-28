import Lift
import Space
import BaseCount
import Surj

/- The clause *set* of the arithmetic lift is in bijection with the
clause identifiers of the typed lift whose input has every address
through the bound as a variable. This includes unused addresses. -/
namespace ArithCheck173
open DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable
variable {η : Family} {a : ℕ} {A : ThreeCNF}

def encodeTriple (E : Encoding η a A) (c : A.Clause) : Triples η a :=
  ⟨writeRow A E.var c,E.has c⟩

theorem SectionOf.injective (S : SectionOf η a A) : Function.Injective (encodeTriple S.E) :=
  Function.LeftInverse.injective (g := fun c : Triples η a => S.R.clause c.val) S.clause_id

theorem lifted_injective (S : SectionOf η a A) [NeZero a] :
    Function.Injective (encodeTriple S.E.raised) := by
  have : Nonempty (Lift.Clause A a (Lift.rows a a)) := ⟨.root 0 0⟩
  choose! clause reads using S.lifted_reads
  let T : SectionOf η.lift a (lift a a A) :=
    ⟨S.E.raised,⟨S.R.liftVar,clause,reads⟩,S.var_back,Trim173.distinct _ a a (NeZero.pos a)⟩
  exact T.injective

theorem lifted_bijection (η : Family) (a : ℕ) [NeZero a] (c₀ : Triples η a) :
    Function.Bijective (encodeTriple (Space.assign η a).raised) := by
  refine ⟨lifted_injective (Space.sectionCode η a c₀),?_⟩
  rintro ⟨C,h⟩
  obtain ⟨c,eq⟩ := (Space.assign η a).covers_next (Space.covers_var η a) (Space.covers_row η a) C h
  exact ⟨c,Subtype.ext eq⟩

def six (V C q K : ℕ) : ℕ :=
  K*q + (V + 3*C)*q*2*K*(K+2) + (V + 3*C)*q*2*K*K*(K-1) +
    (V + 3*C)*q*K*K*q*2 + C*3*q*K*K*2 + C*K

theorem step_count (d a : ℕ) [NeZero a] :
    Nat.card (Triples (etaFamily (d+1)) a) =
      six ((etaFamily d).bound a + 1) (Nat.card (Triples (etaFamily d) a)) a (Lift.rows a a) := by
  obtain ⟨c⟩ := triples_nonempty d a
  have eq := Nat.card_congr (Equiv.ofBijective _ (lifted_bijection _ _ c))
  change Nat.card (Lift.Clause (coded (etaFamily d) a) a (Lift.rows a a)) =
    Nat.card (Triples (etaFamily (d+1)) a) at eq
  rw [← eq,lift_clauses]
  have card : Nat.card (coded (etaFamily d) a).Var = (etaFamily d).bound a + 1 := Nat.card_fin _
  rw [card]
  rfl

theorem first_exact :
    Nat.card (Triples (etaFamily 1) 1) = 2948 * (etaFamily 0).bound (1:ℕ) + 50864 := by
  rw [step_count 0 1,base_count]
  generalize (etaFamily 0).bound (1:ℕ) = B
  unfold six Lift.rows
  ring

theorem extra_exact :
    Nat.card (Triples (etaFamily 1) 1) - 56760 = 2948 * ((etaFamily 0).bound (1:ℕ) - 2) := by
  rw [first_exact]
  generalize (etaFamily 0).bound (1:ℕ) = B
  omega

#print axioms SectionOf.injective
#print axioms lifted_injective
#print axioms lifted_bijection
#print axioms step_count
#print axioms first_exact
#print axioms extra_exact
end ArithCheck173
