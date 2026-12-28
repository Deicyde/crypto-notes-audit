import Circuit
import Fifty

namespace Bridge146
open Flags146 Complexity

def combine (a b c d e f : Bool) : Nat :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat

def pack (x : Fin 6 → Bool) := combine (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem bits (x : Fin 6 → Bool) :
    pack x < 64 ∧ (pack x).testBit 0 = x 0 ∧ (pack x).testBit 1 = x 1 ∧
    (pack x).testBit 2 = x 2 ∧ (pack x).testBit 3 = x 3 ∧
    (pack x).testBit 4 = x 4 ∧ (pack x).testBit 5 = x 5 := by
  have check : ∀ a b c d e f : Bool, let t := combine a b c d e f
      t < 64 ∧ t.testBit 0 = a ∧ t.testBit 1 = b ∧ t.testBit 2 = c ∧
      t.testBit 3 = d ∧ t.testBit 4 = e ∧ t.testBit 5 = f := by decide +kernel
  exact check _ _ _ _ _ _

theorem dot_eq (x y : Fin 6 → Bool) :
    dot (pack x) (pack y) =
    ((x 0 && y 0) ^^ (x 1 && y 1) ^^ (x 2 && y 2) ^^
      (x 3 && y 3) ^^ (x 4 && y 4) ^^ (x 5 && y 5)) := by
  have ⟨_,a,b,c,d,e,f⟩ := bits x
  have ⟨_,g,h,i,j,k,l⟩ := bits y
  simp only [dot,a,b,c,d,e,f,g,h,i,j,k,l]

theorem from_list {X α : Type} [Inhabited α] (F : X → X → Bool)
    (rect : List α) (A B : α → X → Bool)
    (spec : ∀ x y, (∃ r ∈ rect, A r x = true ∧ B r y = true) ↔ F x y = false) :
    ∃ (a b : X → Fin (rect.length+1) → Bool) (g : (Inputs rect.length → Bool) → Bool),
      InSizeDepth .andOr g (rect.length+1) 2 ∧
      ∀ x y, F x y = g (Sum.elim (a x) (b y)) := by
  let atIndex := fun j : Fin (rect.length+1) => (rect[j.val]?).getD default
  have slot (i : Fin rect.length) : atIndex i.castSucc = rect.get i := by
    simp [atIndex, i.isLt]
  refine ⟨fun x j => A (atIndex j) x,fun y j => B (atIndex j) y,?_⟩
  apply realizes F (fun j => A (atIndex j)) (fun j => B (atIndex j))
  intro x y
  rw [← spec]
  simp only [slot]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,List.get_mem rect i,hi⟩
  · rintro ⟨r,hr,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨i,h⟩

theorem packed_circuit :
    ∃ (a b : (Fin 6 → Bool) → Fin 51 → Bool) (g : (Inputs 50 → Bool) → Bool),
      InSizeDepth .andOr g 51 2 ∧
      ∀ x y, dot (pack x) (pack y) = g (Sum.elim (a x) (b y)) := by
  have ready := from_list (fun x y => dot (pack x) (pack y)) boxes
    (fun b x => b.1.contains (pack x)) (fun b y => b.2.testBit (pack y)) (by
      intro x y
      simp only [List.contains_iff_mem]
      exact exact_cover _ _ (bits x).1 (bits y).1)
  rw [shape.1] at ready
  exact ready

theorem xor_six : ∀ a b c d e f : Bool,
    (decide ((a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat) % 2 = 1)) =
    (a ^^ b ^^ c ^^ d ^^ e ^^ f) := by decide +kernel

#print axioms bits
#print axioms dot_eq
#print axioms from_list
#print axioms packed_circuit
#print axioms xor_six
end Bridge146
