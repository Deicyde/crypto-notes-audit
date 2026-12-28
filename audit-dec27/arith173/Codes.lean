import TrimArith

namespace ArithCheck173
open ProofSystems DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable

def writeLit {V : Type} (e : V → ℕ) (l : Literal V) : ℕ := literal (e l.1) l.2

def writeRow (A : ThreeCNF) (e : A.Var → ℕ) (c : A.Clause) : Fin 3 → ℕ :=
  fun j => writeLit e (A.lit c j)

structure Encoding (η : Family) (a : ℕ) (A : ThreeCNF) where
  var : A.Var → ℕ
  bounded : ∀ v, var v ≤ η.bound a
  has : ∀ c, η.Has a (writeRow A var c)

structure SectionOf (η : Family) (a : ℕ) (A : ThreeCNF) where
  E : Encoding η a A
  R : Reading η a A
  back : Function.LeftInverse R.var E.var
  unique : Function.Injective A.clause

variable {η : Family} {a : ℕ} {A : ThreeCNF}

theorem SectionOf.clause_id (S : SectionOf η a A) (c : A.Clause) :
    S.R.clause (writeRow A S.E.var c) = c := by
  apply S.unique
  have he (j : Fin 3) : A.lit (S.R.clause (writeRow A S.E.var c)) j = A.lit c j :=
    (S.R.reads _ (S.E.has c) j).symm.trans (read_literal (S.back (A.lit c j).1))
  simp only [ThreeCNF.clause,he]

#print axioms SectionOf.clause_id
end ArithCheck173
