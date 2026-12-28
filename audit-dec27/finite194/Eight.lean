import Regular

/- The eight-letter arrays from v1-audit/194/Actions.lean, lifted to a
homomorphism on the group G of the pinned presentation. -/
namespace WallAudit.Eight
open RelationGap

abbrev P := Equiv.Perm (Fin 8)

def swap (f : Fin 8 → Fin 8) (h : ∀ i, f (f i) = i) : P := ⟨f,f,h,h⟩
def rotate (f : Fin 8 → Fin 8) (h : ∀ i, f (f (f i)) = i) : P := ⟨f,f ∘ f,h,h⟩

def a : P := swap (fun i => (#[1,0,5,4,3,2,7,6] : Array (Fin 8))[i.val]'i.isLt) (by decide)
def b : P := swap (fun i => (#[4,6,5,7,0,2,1,3] : Array (Fin 8))[i.val]'i.isLt) (by decide)
def u : P := rotate (fun i => (#[3,7,2,6,1,5,0,4] : Array (Fin 8))[i.val]'i.isLt) (by decide)
def v : P := rotate (fun i => (#[0,1,4,2,3,6,7,5] : Array (Fin 8))[i.val]'i.isLt) (by decide)
def t : P := rotate (fun i => (#[0,1,2,3,7,5,4,6] : Array (Fin 8))[i.val]'i.isLt) (by decide)

def assign : Generator → P
  | .a => a
  | .b => b
  | .u => u
  | .v => v
  | .t => t

theorem respects : ∀ r ∈ Set.range relator, FreeGroup.lift assign r = 1 := by
  rintro _ ⟨i,rfl⟩
  let l := FreeGroup.lift assign
  have ha : l F.a = a := FreeGroup.lift_apply_of (f := assign) (x := Generator.a)
  have hb : l F.b = b := FreeGroup.lift_apply_of (f := assign) (x := Generator.b)
  have hu : l F.u = u := FreeGroup.lift_apply_of (f := assign) (x := Generator.u)
  have hv : l F.v = v := FreeGroup.lift_apply_of (f := assign) (x := Generator.v)
  have ht : l F.t = t := FreeGroup.lift_apply_of (f := assign) (x := Generator.t)
  change l (relator i) = 1
  fin_cases i <;> simp only [relator, map_mul, map_inv, map_pow, ha,hb,hu,hv,ht] <;> exact Equiv.ext (by decide)

theorem least :
    IsLeast {n : ℕ | ∃ f : G →* Equiv.Perm (Fin n), f F.a ≠ 1} 8 := by
  constructor
  · refine ⟨PresentedGroup.toGroup respects, ?_⟩
    have e : PresentedGroup.toGroup respects (F.a : G) = a :=
      PresentedGroup.toGroup.of respects (x := Generator.a)
    intro h
    exact (by decide : a 0 ≠ 0) (congrArg (fun p : P => p 0) (e.symm.trans h))
  · rintro n ⟨f,h⟩
    simpa only [Fintype.card_fin] using Regular.sheets f h

#print axioms respects
#print axioms least
end WallAudit.Eight
