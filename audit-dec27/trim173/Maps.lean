import DepthHierarchy.Formulas.ThreeCNF

/- Order and signs within each of the three-literal clauses are part
of the comparison. The maps need not be injective or surjective. -/
namespace Trim173
open ProofSystems DepthHierarchy

structure Hom (A B : ThreeCNF) where
  var : A.Var → B.Var
  clause : A.Clause → B.Clause
  lit : ∀ c j, B.lit (clause c) j = (var (A.lit c j).1, (A.lit c j).2)

variable {A B C : ThreeCNF}

def Hom.refl (A : ThreeCNF) : Hom A A := ⟨id,id,fun _ _ => rfl⟩

def Hom.thenMap (f : Hom A B) (g : Hom B C) : Hom A C where
  var := g.var ∘ f.var
  clause := g.clause ∘ f.clause
  lit c j := by simp only [Function.comp_apply,g.lit,f.lit]

def Both (A B : ThreeCNF) : Prop := Nonempty (Hom A B) ∧ Nonempty (Hom B A)

theorem Both.refl (A : ThreeCNF) : Both A A := ⟨⟨Hom.refl A⟩,⟨Hom.refl A⟩⟩

theorem Both.trans (h : Both A B) (k : Both B C) : Both A C := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := h
  obtain ⟨⟨u⟩,⟨v⟩⟩ := k
  exact ⟨⟨f.thenMap u⟩,⟨v.thenMap g⟩⟩

#print axioms Hom.thenMap
#print axioms Both.refl
#print axioms Both.trans
end Trim173
