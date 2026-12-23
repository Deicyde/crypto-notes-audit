import FreshPadding

/-!
# A restricted family of closed inputs

A promise index N sets a lower bound on the input length and controls
the proportion of bits that can vary at one length. The same prefix
works for every true and false input of that length in the family.
-/

namespace SizeDepth.GuessedPacking.Domain
open Complexity Shared

def ClosedInput (x : List Bool) : Prop :=
  ∃ Φ : QuantifiedFormula, Φ.IsClosed ∧ encode Φ = x

def PaddedImage (N : ℕ) (x : List Bool) : Prop :=
  ∃ (Φ : QuantifiedFormula) (B : ℕ), Φ.IsClosed ∧
    16*(N+1)*((encode Φ).length+1) ≤ B ∧ encode (FreshPad.pad Φ B) = x

/-- This prefix is computed from N and the total length alone. -/
def commonPrefix (N len : ℕ) : List Bool :=
  let B := (len-11)/4
  [true,true,true,false] ++ FreshPad.blocks (2*B - B/(16*(N+1)))

theorem blocks_add (a b : ℕ) :
    FreshPad.blocks (a+b) = FreshPad.blocks a ++ FreshPad.blocks b := by
  induction a with
  | zero => rw [Nat.zero_add, show FreshPad.blocks 0 = [] by rfl, List.nil_append]
  | succ a ih =>
    rw [Nat.succ_add, FreshPad.blocks_succ, ih, FreshPad.blocks_succ, List.cons_append, List.cons_append]

theorem bound_original {N m B : ℕ} (h : 16*(N+1)*(m+1) ≤ B) : m ≤ B :=
  (Nat.le_succ m).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 16*(N+1))).trans h)

theorem PaddedImage.closed {N : ℕ} {x : List Bool} (h : PaddedImage N x) : ClosedInput x := by
  obtain ⟨Φ,B,closed,bound,rfl⟩ := h
  exact ⟨_,(FreshPad.exact_padding Φ closed B (bound_original bound)).1,rfl⟩

theorem PaddedImage.long_prefix {N : ℕ} {x : List Bool} (h : PaddedImage N x) :
    N ≤ x.length ∧ ∃ tail, x = commonPrefix N x.length ++ tail ∧
      4*(N+1)*tail.length < x.length := by
  obtain ⟨Φ,B,closed,bound,rfl⟩ := h
  have len := (FreshPad.exact_padding Φ closed B (bound_original bound)).2.1
  have huge : 16*(N+1) ≤ B := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans bound
  rw [len]
  refine ⟨by omega, ?_⟩
  let d := B/(16*(N+1))
  let r := 2*B-d
  let p := [true,true,true,false] ++ FreshPad.blocks r
  have low : (encode Φ).length + 1 ≤ d := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 16*(N+1))).2
    rw [Nat.mul_comm]
    exact bound
  have high : d ≤ B := Nat.div_le_self _ _
  have cut : r ≤ FreshPad.count B (encode Φ).length := by
    unfold r FreshPad.count
    omega
  have split : FreshPad.blocks (FreshPad.count B (encode Φ).length) =
      FreshPad.blocks r ++ FreshPad.blocks (FreshPad.count B (encode Φ).length - r) := by
    rw [← blocks_add,Nat.add_sub_of_le cut]
  let tail := FreshPad.blocks (FreshPad.count B (encode Φ).length - r) ++
    [true,true,false,false,false] ++ (encode Φ).drop 1
  have equal : encode (FreshPad.pad Φ B) = p ++ tail := by
    rw [FreshPad.encode_pad]
    simp only [FreshPad.bits, split, p, tail, List.append_assoc]
  have common : commonPrefix N (4*B+11) = p := by
    unfold commonPrefix
    rw [show (4*B+11-11)/4 = B by omega]
  refine ⟨tail, common.symm ▸ equal, ?_⟩
  have total := len
  rw [equal,List.length_append] at total
  have plen : p.length = 4 + 2*r := by
    unfold p
    rw [List.length_append, FreshPad.blocks_length]
    rfl
  have short : tail.length ≤ 9*d := by unfold r at plen; omega
  have cap : 16*(N+1)*d ≤ B := Nat.mul_div_le _ _
  calc
    4*(N+1)*tail.length ≤ 4*(N+1)*(9*d) := Nat.mul_le_mul_left _ short
    _ = 36*((N+1)*d) := by ring
    _ < 4*B+11 := by rw [Nat.mul_assoc] at cap; omega

#print axioms PaddedImage.closed
#print axioms PaddedImage.long_prefix
end SizeDepth.GuessedPacking.Domain
