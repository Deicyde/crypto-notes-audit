import Std
import Shared.Complexity.Definitions.Circuit

/- The charged gates and their depth are the original circuit model.
   A list of rectangles decides the zero set. Each party can supply enough
   local bits to test its own side of each rectangle. -/
namespace Bridge146
open Complexity
abbrev Inputs (m : Nat) := Fin (m+1) ⊕ Fin (m+1)

def wire (m : Nat) (j : Fin (m+1)) (a : Fin (m+2)) : Source (Inputs m) (m+1) :=
  if j.val = m then
    if ha : a.val < m then .gate ⟨a.val,by omega⟩ else .const true
  else if a.val = 0 then .input (.inl j) else .input (.inr j)

theorem precedes {m : Nat} (j : Fin (m+1)) (a : Fin (m+2)) (i : Fin (m+1))
    (h : wire m j a = .gate i) : i.val < m ∧ j.val = m := by
  unfold wire at h
  split at h
  · split at h
    · cases h
      exact ⟨by simp_all, by assumption⟩
    · contradiction
  · split at h <;> contradiction

def coverCircuit (m : Nat) : Circuit (Inputs m) Unit where
  size := m+1
  gate := fun j => (Gate.and (m+2)).negate (fun _ => false) (decide (j.val ≠ m))
  arg := wire m
  out := fun _ => .gate (Fin.last m)
  acyclic := by
    intro j a i h
    have ⟨hi,hj⟩ := precedes j a i h
    exact Fin.lt_def.mpr (hj.symm ▸ hi)

theorem over (m : Nat) : (coverCircuit m).Over .andOr := by
  intro j
  exact ⟨Gate.and (m+2),⟨_,rfl⟩,fun _ => false,decide (j.val ≠ m),rfl⟩

theorem depth (m : Nat) : (coverCircuit m).DepthAtMost 2 := by
  refine ⟨fun i => if i.val = m then 1 else 0,?_⟩
  intro j a i h
  obtain ⟨hi, hj⟩ := precedes (m:=m) j a i h
  simp [hj,Nat.ne_of_lt hi]

variable {m : Nat} (z : Inputs m → Bool)

def read : Source (Inputs m) (m+1) → Bool
  | .input i => z i
  | .const b => b
  | .gate j => (coverCircuit m).value z j

theorem compute (i : Fin (m+1)) :
    (coverCircuit m).value z i =
    (decide (i.val ≠ m) ^^ decide (∀ a : Fin (m+2), read z (wire m i a) = true)) := by
  rw [Circuit.value.eq_def (coverCircuit m) z i]
  refine Eq.trans (b := ((coverCircuit m).gate i).fn (fun a => read z (wire m i a))) ?_ ?_
  · apply congrArg
    funext a
    change _ = read z ((coverCircuit m).arg i a)
    split <;> simp_all [read]
  simp only [coverCircuit, Gate.negate, Gate.and, Bool.false_xor]

theorem row (i : Fin (m+1)) (hi : i.val < m) :
    (coverCircuit m).value z i = true ↔ ¬ (z (.inl i) = true ∧ z (.inr i) = true) := by
  rw [compute, decide_eq_true (Nat.ne_of_lt hi)]
  simp only [Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  apply not_congr
  simp only [wire, ite_eq_right (Nat.ne_of_lt hi)]
  constructor
  · intro h
    exact ⟨h ⟨0, by omega⟩, h ⟨1, by omega⟩⟩
  · rintro ⟨l,r⟩ a
    split <;> simp [read, l, r]

theorem top : (coverCircuit m).eval z () = true ↔
    ¬ ∃ i : Fin m, z (.inl i.castSucc) = true ∧ z (.inr i.castSucc) = true := by
  change (coverCircuit m).value z (Fin.last m) = true ↔ _
  rw [compute]
  simp only [Fin.val_last, ne_eq, not_true_eq_false, decide_false, Bool.false_xor,
    decide_eq_true_eq, wire, ite_true]
  constructor
  · rintro h ⟨i, hi⟩
    have h' := h ⟨i.val,by omega⟩
    rw [dite_eq_left (show (⟨i.val,by omega⟩ : Fin (m+2)).val < m from i.isLt)] at h'
    exact (row z i.castSucc i.isLt).mp h' hi
  · intro no a
    split
    · rename_i ha
      let i : Fin m := ⟨a.val,ha⟩
      exact (row z i.castSucc ha).mpr (fun h => no ⟨i,h⟩)
    · rfl

theorem realizes {X : Type} (F : X → X → Bool) (A B : Fin (m+1) → X → Bool)
    (spec : ∀ x y, (∃ i : Fin m, A i.castSucc x = true ∧ B i.castSucc y = true) ↔ F x y = false) :
    ∃ g : (Inputs m → Bool) → Bool, InSizeDepth .andOr g (m+1) 2 ∧
      ∀ x y, F x y = g (Sum.elim (fun i => A i x) (fun i => B i y)) := by
  refine ⟨fun z => (coverCircuit m).eval z (),⟨coverCircuit m,over m,Nat.le_refl _,depth m,rfl⟩,?_⟩
  intro x y
  apply Bool.eq_iff_iff.mpr
  rw [top]
  simp only [Sum.elim_inl, Sum.elim_inr, spec]
  cases F x y <;> simp

#print axioms precedes
#print axioms over
#print axioms depth
#print axioms compute
#print axioms row
#print axioms top
#print axioms realizes
end Bridge146
