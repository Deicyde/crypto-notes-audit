import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic

/-! A sparse change on a single sheet forces a global condition on the core.
All actions in the statements are right actions. -/
namespace Core195
open FreeGroup
variable {I X C : Type} [DecidableEq X] [AddCommGroup C]

def right {Y : Type} (a : FreeGroup I →* Equiv.Perm Y) (g : FreeGroup I) :=
  a g⁻¹

theorem step {Y : Type} (a : FreeGroup I →* Equiv.Perm Y) (g h : FreeGroup I) (x : Y) :
    right a (g*h) x = right a h (right a g x) := by
  simp [right]

theorem undo {Y : Type} (a : FreeGroup I →* Equiv.Perm Y) (g : FreeGroup I) (x : Y) :
    right a g⁻¹ (right a g x) = x := by
  rw [← step,mul_inv_cancel]
  simp [right]

variable (a : FreeGroup I →* Equiv.Perm X) (r : X) (χ : FreeGroup I → C)

def addAt (i : I) : Equiv.Perm (X × C) where
  toFun z := (right a (of i) z.1, z.2 + if z.1 = r then χ (of i) else 0)
  invFun z := (right a (of i)⁻¹ z.1,
    z.2 - if right a (of i)⁻¹ z.1 = r then χ (of i) else 0)
  left_inv := by rintro ⟨x,c⟩;simp [undo]
  right_inv := by
    rintro ⟨x,c⟩
    have back := undo a (of i)⁻¹ x
    rw [inv_inv] at back
    simp [back]

def cover : FreeGroup I →* Equiv.Perm (X × C) := FreeGroup.lift fun i => (addAt a r χ i)⁻¹

theorem generator (i : I) (x : X) (c : C) :
    right (cover a r χ) (of i) (x,c) =
      (right a (of i) x,c + if x = r then χ (of i) else 0) := by
  unfold right cover
  rw [_root_.map_inv, lift_apply_of, inv_inv]
  rfl

theorem away (i : I) (x : X) (c : C) (outside : x ≠ r) :
    right (cover a r χ) (of i) (x,c) = (right a (of i) x,c) := by
  simp [generator,outside]

def fix {Y : Type} (b : FreeGroup I →* Equiv.Perm Y) (y : Y) : Subgroup (FreeGroup I) where
  carrier := {g | right b g y = y}
  one_mem' := by change right b 1 y = y; unfold right;rw [inv_one, _root_.map_one];rfl
  mul_mem' := by
    intro g h e f
    change right b g y = y at e
    change right b (g*h) y = y
    rw [step,e]; exact f
  inv_mem' := by
    intro g e
    change right b g y = y at e
    have h := undo b g y
    rw [e] at h
    exact h

variable [Fintype X] (plus : ∀ g h, χ (g*h) = χ g + χ h)
include plus

theorem zero : χ 1 = 0 := by
  have h := plus 1 1
  rw [one_mul] at h
  exact (add_left_cancel (show χ 1 + χ 1 = χ 1 + 0 from by rw [add_zero]; exact h.symm))

theorem inverse (g : FreeGroup I) : χ g⁻¹ = -χ g := by
  apply add_left_cancel (a := χ g)
  rw [← plus,mul_inv_cancel,zero χ plus,add_neg_cancel]

/-- Sum over base sheets, without dividing by their number. -/
theorem increment (g : FreeGroup I) :
    ∃ f : X → C, (∀ x c, right (cover a r χ) g (x,c) = (right a g x,c + f x)) ∧
      ∑ x, f x = χ g := by
  induction g using FreeGroup.induction_on with
  | one => exact ⟨fun _ => 0, by simp [right], by simp [zero χ plus]⟩
  | of i => exact ⟨fun x => if x = r then χ (of i) else 0, generator a r χ i, by simp⟩
  | inv_of i ih =>
    obtain ⟨f,e,sum⟩ := ih
    refine ⟨fun x => -f (right a (of i)⁻¹ x),?_,?_⟩
    · intro x c
      apply (right (cover a r χ) (of i)).injective
      have cancel {Y : Type} (b : FreeGroup I →* Equiv.Perm Y) (y : Y) :
          right b (of i) (right b (of i)⁻¹ y) = y := by
        rw [← step,inv_mul_cancel];simp [right]
      rw [cancel,e,cancel,add_assoc,neg_add_cancel,add_zero]
    · rw [Finset.sum_neg_distrib,Equiv.sum_comp,sum,inverse χ plus]
  | mul g h hg hh =>
    obtain ⟨f,ef,sf⟩ := hg
    obtain ⟨l,el,sl⟩ := hh
    refine ⟨fun x => f x + l (right a g x),?_,?_⟩
    · intro x c
      rw [step,ef,el,step,add_assoc]
    · rw [Finset.sum_add_distrib,Equiv.sum_comp,sf,sl,plus]

theorem refines : fix (cover a r χ) (r,0) ≤ fix a r := by
  intro g hg
  change right (cover a r χ) g (r,0) = (r,0) at hg
  obtain ⟨_,e,_⟩ := increment a r χ plus g
  rw [e] at hg
  exact congrArg Prod.fst hg

theorem core (transitive : ∀ x, ∃ t, right a t r = x) (g : FreeGroup I)
    (h : g ∈ (fix (cover a r χ) (r,0)).normalCore) : χ g = 0 := by
  obtain ⟨f,ef,sf⟩ := increment a r χ plus g
  rw [← sf]
  refine Finset.sum_eq_zero fun x _ => ?_
  obtain ⟨t,rfl⟩ := transitive x
  have atRoot : right (cover a r χ) (t*g*t⁻¹) (r,0) = (r,0) := h t
  have loop := congrArg (right (cover a r χ) t) atRoot
  rw [← step, mul_assoc (t*g), inv_mul_cancel,mul_one,step] at loop
  obtain ⟨f',et,_⟩ := increment a r χ plus t
  rw [et,ef] at loop
  exact add_left_cancel (show 0 + f' r + f (right a t r) = 0 + f' r + 0 from by
    rw [add_zero];exact congrArg Prod.snd loop)

#print axioms step
#print axioms undo
#print axioms generator
#print axioms away
#print axioms zero
#print axioms inverse
#print axioms increment
#print axioms refines
#print axioms core
end Core195
