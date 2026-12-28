import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-! A fixed finite list of binary predictions. One index is allowed for the
entire vector. The list may have repeated entries or no entries. -/
noncomputable section
namespace Lists148
open Finset

variable {n : ℕ} {I : Type} [Fintype I]

def mismatches (x y : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => x i ≠ y i

def ball (x : Fin n → Bool) (e : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun y => (mismatches x y).card ≤ e

/-- Sending a vector to its set of errors gives a bijection with all
j-subsets of the positions, including when j is greater than n. -/
theorem sphere (x : Fin n → Bool) (j : ℕ) :
    (univ.filter fun y => (mismatches x y).card = j).card = n.choose j := by
  have count : (powersetCard j (univ : Finset (Fin n))).card = n.choose j := by
    rw [card_powersetCard,card_univ,Fintype.card_fin]
  refine Eq.trans ?_ count
  refine card_bij (fun y _ => mismatches x y) ?_ ?_ ?_
  · intro y hy
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hy).2⟩
  · intro y _ z _ eq
    funext i
    have bit : ∀ a b c : Bool, (a ≠ b ↔ a ≠ c) → b = c := by decide
    apply bit (x i)
    have h : i ∈ mismatches x y ↔ i ∈ mismatches x z := by rw [eq]
    simpa [mismatches] using h
  · intro t ht
    let y := fun i => if i ∈ t then !(x i) else x i
    have eq : mismatches x y = t := by
      ext i
      by_cases hi : i ∈ t <;> simp [mismatches,y,hi]
    refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩, eq⟩
    rw [eq]
    exact (mem_powersetCard.mp ht).2

theorem volume (x : Fin n → Bool) (e : ℕ) :
    (ball x e).card = ∑ j ∈ range (e+1), n.choose j := by
  have split := sum_card_fiberwise_eq_card_filter univ (range (e+1))
    (fun y => (mismatches x y).card)
  simp only [mem_range, Nat.lt_succ_iff, sphere] at split
  exact split.symm

/-- Rational probability of an event under the uniform distribution. -/
def uniform (s : Finset (Fin n → Bool)) : ℚ :=
  (s.card : ℚ) / Fintype.card (Fin n → Bool)

theorem probability {s : Finset (Fin n → Bool)} {m : ℕ} (h : s.card ≤ m) :
    uniform s ≤ (m : ℚ) / 2^n := by
  unfold uniform
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
    (Nat.cast_nonneg (Fintype.card (Fin n → Bool)))).trans_eq ?_
  rw [Fintype.card_pi_const,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]

variable (f : I → (Fin n → Bool))

theorem equal_iff (y : Fin n → Bool) :
    y ∈ univ.image f ↔ ∃ i, f i = y := by simp

theorem count_equal : (univ.image f).card ≤ Fintype.card I :=
  card_image_le.trans_eq card_univ

theorem prob_equal : uniform (univ.image f) ≤ (Fintype.card I : ℚ) / 2^n :=
  probability (count_equal f)

theorem close_iff (e : ℕ) (y : Fin n → Bool) :
    y ∈ univ.biUnion (fun i => ball (f i) e) ↔
      ∃ i, (mismatches (f i) y).card ≤ e := by simp [ball]

theorem count_close (e : ℕ) :
    (univ.biUnion (fun i => ball (f i) e)).card ≤
      Fintype.card I * ∑ j ∈ range (e+1), n.choose j := by
  refine card_biUnion_le.trans_eq ?_
  simp only [volume, sum_const, card_univ, Nat.nsmul_eq_mul]

theorem prob_close (e : ℕ) :
    uniform (univ.biUnion (fun i => ball (f i) e)) ≤
      ((Fintype.card I * ∑ j ∈ range (e+1), n.choose j : ℕ) : ℚ) / 2^n :=
  probability (count_close f e)

#print axioms mismatches
#print axioms ball
#print axioms sphere
#print axioms volume
#print axioms uniform
#print axioms probability
#print axioms equal_iff
#print axioms count_equal
#print axioms prob_equal
#print axioms close_iff
#print axioms count_close
#print axioms prob_close

end Lists148
