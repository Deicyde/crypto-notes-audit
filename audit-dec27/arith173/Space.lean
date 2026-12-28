import Codes
import Padding

/- The full set of arithmetic triples in the standard natural numbers
forms a third finite formula. Its unused address space is retained. -/
namespace ArithCheck173
open ProofSystems DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable
open Trim173

def coded (η : Family) (a : ℕ) : ThreeCNF where
  Var := Fin (η.bound a + 1)
  Clause := Triples η a
  finiteClause := triples_finite η a
  lit c j := (⟨half (c.val j),Nat.lt_succ_of_le ((half_le _).trans (η.le_bound c.property j))⟩,
    decide (c.val j ≠ 2 * half (c.val j)))

namespace Space
variable (η : Family) (a : ℕ)

theorem restore (l : ℕ) : literal (half l) (decide (l ≠ 2 * half l)) = l := by
  have cases := eq_half_iff.mp (rfl : half l = half l)
  by_cases h : l = 2 * half l
  · rw [decide_eq_false (not_not.mpr h)]
    exact h.symm
  · rw [decide_eq_true h]
    change 2 * half l + 1 = l
    omega

theorem identity (c : Triples η a) :
    writeRow (coded η a) Fin.val c = c.val := by
  funext j
  exact restore (c.val j)

def assign : Encoding η a (coded η a) where
  var := Fin.val
  bounded v := Nat.le_of_lt_succ v.isLt
  has c := (congrArg (η.Has a) (identity η a c)).mpr c.property

theorem covers_var (y : ℕ) (h : y ≤ η.bound a) : ∃ v, (assign η a).var v = y :=
  ⟨⟨y,Nat.lt_succ_of_le h⟩,rfl⟩

theorem covers_row (C : Fin 3 → ℕ) (h : η.Has a C) :
    ∃ c, writeRow (coded η a) (assign η a).var c = C :=
  ⟨⟨C,h⟩,identity η a ⟨C,h⟩⟩

theorem unique : Function.Injective (coded η a).clause := by
  intro c d eq
  have point : ∀ j, (coded η a).lit c j = (coded η a).lit d j := by
    simp only [ThreeCNF.clause,List.cons.injEq] at eq
    exact fun | 0 => eq.1 | 1 => eq.2.1 | 2 => eq.2.2.1
  apply Subtype.ext
  rw [← identity η a c,← identity η a d]
  exact funext fun j => congrArg (writeLit Fin.val) (point j)

def readAt (y : ℕ) : Fin (η.bound a + 1) :=
  if h : y ≤ η.bound a then ⟨y,Nat.lt_succ_of_le h⟩ else 0

theorem read_id (v : Fin (η.bound a + 1)) : readAt η a v.val = v := by
  unfold readAt
  rw [dite_eq_left (Nat.le_of_lt_succ v.isLt)]

noncomputable def sectionCode (defaultRow : Triples η a) : SectionOf η a (coded η a) := by
  classical
  let row (C : Fin 3 → ℕ) : Triples η a := if h : η.Has a C then ⟨C,h⟩ else defaultRow
  refine ⟨assign η a,⟨readAt η a,row,?_⟩,read_id η a,unique η a⟩
  intro C h j
  have e : row C = ⟨C,h⟩ := dite_eq_left h
  rw [e]
  refine Prod.ext ?_ rfl
  exact read_id η a ⟨half (C j),Nat.lt_succ_of_le ((half_le _).trans (η.le_bound h j))⟩

#print axioms restore
#print axioms identity
#print axioms assign
#print axioms covers_var
#print axioms covers_row
#print axioms unique
#print axioms read_id
#print axioms sectionCode
end Space
end ArithCheck173
