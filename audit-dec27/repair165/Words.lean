import Std
import Shared.Complexity.Definitions.WordRAM
import RamLinearTime.Definitions.InMemory

namespace Widen
open Complexity.WordRAM

variable {w W : Nat}

/-- The physical mask for a w-bit simulated word. -/
def mask (w W : Nat) : BitVec W := (BitVec.allOnes w).setWidth W

theorem masked (h : w ≤ W) (a : BitVec W) :
    a &&& mask w W = (a.setWidth w).setWidth W := by
  rw [BitVec.toNat_eq, BitVec.toNat_and, mask, BitVec.toNat_setWidth_of_le h,
    BitVec.toNat_allOnes, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth_of_le h, BitVec.toNat_setWidth]

theorem down_up (h : w ≤ W) (a : BitVec w) : (a.setWidth W).setWidth w = a := by
  rw [BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

theorem wide_eq (h : w ≤ W) (a b : BitVec w) :
    a.setWidth W = b.setWidth W ↔ a = b := by
  rw [BitVec.toNat_eq, BitVec.toNat_setWidth_of_le h,
    BitVec.toNat_setWidth_of_le h, BitVec.toNat_inj]

theorem wide_lt (h : w ≤ W) (a b : BitVec w) :
    a.setWidth W < b.setWidth W ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_setWidth_of_le h,
    BitVec.toNat_setWidth_of_le h, BitVec.lt_def]

theorem library_op (h : w ≤ W) (op : Op) (a b : BitVec w) :
    (op.eval (a.setWidth W) (b.setWidth W)).setWidth w = op.eval a b := by
  cases op <;> simp only [Op.eval]
  · rw [BitVec.setWidth_add _ _ h, down_up h, down_up h]
  · rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h,
      BitVec.setWidth_neg_of_le h, down_up h, down_up h, BitVec.sub_eq_add_neg]
  · rw [BitVec.setWidth_mul _ _ h, down_up h, down_up h]
  · rw [BitVec.udiv_def, BitVec.setWidth_ofNat_of_le h, BitVec.toNat_setWidth_of_le h,
      BitVec.toNat_setWidth_of_le h, BitVec.udiv_def]
  · rw [BitVec.umod_def, BitVec.setWidth_ofNat_of_le h, BitVec.toNat_setWidth_of_le h,
      BitVec.toNat_setWidth_of_le h, BitVec.umod_def]
  · rw [BitVec.setWidth_and, down_up h, down_up h]
  · rw [BitVec.setWidth_or, down_up h, down_up h]
  · rw [BitVec.setWidth_xor, down_up h, down_up h]
  · rw [BitVec.setWidth_shiftLeft_of_le h, down_up h, BitVec.toNat_setWidth_of_le h]
  · rw [BitVec.toNat_setWidth_of_le h, ← BitVec.setWidth_ushiftRight h, down_up h]
  · simp only [wide_lt h]
    split <;> exact BitVec.setWidth_ofNat_of_le h _

theorem memory_op (h : w ≤ W) (op : RamLinearTime.InMemory.Op) (a b : BitVec w) :
    (op.eval (a.setWidth W) (b.setWidth W)).setWidth w = op.eval a b := by
  cases op with
  | add => exact library_op h .add a b
  | sub => exact library_op h .sub a b
  | mul => exact library_op h .mul a b
  | div => exact library_op h .div a b
  | shiftLeft => exact library_op h .shiftLeft a b
  | shiftRight => exact library_op h .shiftRight a b
  | and => exact library_op h .and a b
  | or => exact library_op h .or a b
  | xor => exact library_op h .xor a b

/-- The register assignment part of the two instructions d := value, d := d AND mask. -/
def RegOK (s : Nat → BitVec w) (b : Nat → BitVec W) : Prop :=
  b 0 = mask w W ∧ ∀ r, b (r+6) = (s r).setWidth W

def MemOK (s : BitVec w → BitVec w) (b : BitVec W → BitVec W) : Prop :=
  ∀ i, (b (i.setWidth W)).setWidth w = s i

theorem store_ok (h : w ≤ W) {s : BitVec w → BitVec w} {b : BitVec W → BitVec W}
    (hb : MemOK s b) (a v : BitVec w) :
    MemOK (fun i => if i = a then v else s i)
      (fun i => if i = a.setWidth W then v.setWidth W else b i) := by
  intro i
  simp only [wide_eq h]
  split
  · exact down_up h v
  · exact hb i

theorem assign_ok (h : w ≤ W) {s : Nat → BitVec w} {b : Nat → BitVec W}
    (hb : RegOK s b) (d : Nat) (v : BitVec W) :
    RegOK (fun r => if r = d then v.setWidth w else s r)
      (fun r => if r = d+6 then v &&& b 0 else if r = 1 then v else b r) := by
  constructor
  · exact hb.1
  · intro r
    simp only [Nat.add_right_cancel_iff, hb.1, hb.2, masked h, show r+6 ≠ 1 by omega, ite_false]
    split <;> rfl

theorem scratch_ok {s : Nat → BitVec w} {b : Nat → BitVec W}
    (hb : RegOK s b) : RegOK s (fun r => if r = 1 then 0 else b r) := by
  constructor
  · exact hb.1
  · intro r
    simp only [show r + 6 ≠ 1 by omega, ite_false]
    exact hb.2 r

/-- Flatten the code into pairs. Jump targets are the *physical* positions. -/
def expand {α : Type} (f : α → α × α) : List α → List α
  | [] => []
  | i::p => (f i).1 :: (f i).2 :: expand f p

def pos (b pc : Nat) := b + 2*pc

theorem pos_succ (b pc : Nat) : pos b (pc+1) = pos b pc + 2 := by unfold pos; omega

theorem expand_len {α : Type} (f : α → α × α) (p : List α) :
    (expand f p).length = 2*p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [expand, List.length_cons, ih]; omega

theorem expand_lookup {α : Type} (f : α → α × α) (p : List α) (pc : Nat) :
    (expand f p)[2*pc]? = p[pc]?.map (fun i => (f i).1) ∧
    (expand f p)[2*pc+1]? = p[pc]?.map (fun i => (f i).2) := by
  induction p generalizing pc with
  | nil => simp [expand]
  | cons i p ih =>
    cases pc with
    | zero => exact ⟨rfl,rfl⟩
    | succ pc =>
      rw [show 2*(pc+1) = 2*pc+2 by omega]
      exact ih pc

theorem code_fetch {α : Type} (f : α → α × α) (pre p : List α) (pc : Nat) :
    (pre ++ expand f p)[pos pre.length pc]? = p[pc]?.map (fun i => (f i).1) ∧
    (pre ++ expand f p)[pos pre.length pc+1]? = p[pc]?.map (fun i => (f i).2) := by
  unfold pos
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, show pre.length + 2*pc+1 - pre.length = 2*pc+1 by omega]
  exact expand_lookup f p pc

#print axioms masked
#print axioms library_op
#print axioms memory_op
#print axioms store_ok
#print axioms assign_ok
#print axioms code_fetch
end Widen
