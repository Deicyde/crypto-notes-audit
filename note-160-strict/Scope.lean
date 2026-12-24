import OriginalShape
import StrictBound

/-!
# An explicit separation of the promised input classes

One total answer rule agrees with QBF on every strictly alternating
prefix, including those beginning universally, at any clause width.
It disagrees on every encoding with the unmodified referee prefix.
This statement has no hypothesis about the rule's running time.
-/
noncomputable section
namespace SizeDepth.Strict
open Complexity ProofSystems Reduction Original

def AlternatingInput (x : List Bool) : Prop :=
  ∃ Φ : QuantifiedFormula, Φ.1.IsChain (fun p r => p.1 ≠ r.1) ∧ encode Φ = x

def flipped : Lang := {x | x ∈ QBF ↔ AlternatingInput x}

theorem correct_on_alternating (x : List Bool) (hx : AlternatingInput x) :
    x ∈ flipped ↔ x ∈ QBF :=
  ⟨fun h => h.mpr hx, fun yes => iff_of_true yes hx⟩

theorem correct_on_promise (x : List Bool) (hx : Restricted x) :
    x ∈ flipped ↔ x ∈ QBF := by
  obtain ⟨Φ, _, _, _, h, eq⟩ := hx
  exact correct_on_alternating x ⟨Φ, h, eq⟩

theorem off_prefix (q : List (Bool × Binary ℕ)) (m : CNF (Binary ℕ))
    (bad : ¬ q.IsChain (fun p r => p.1 ≠ r.1)) : ¬ AlternatingInput (encode (q,m)) := by
  rintro ⟨Φ,h,eq⟩
  obtain rfl := encode_injective eq
  exact bad h

theorem opposite {Q τ : Type} [Finite Q] [Finite τ] (M : PlainMachine Q τ)
    [Coded (Alphabet Q τ)] (r : ℕ) (m : CNF (Binary ℕ)) :
    let q := quantifiers (Alphabet Q τ) ((r+1)*(Nat.log 2 r+4))
    encode (q,m) ∈ flipped ↔ encode (q,m) ∉ QBF := by
  dsimp only
  have outside := off_prefix _ m (referee_prefix M r)
  exact ⟨fun h yes => outside (h.mp yes), fun no => iff_of_false no outside⟩

/-- One pass through the old constructor reverses the answer on every
input, even if the mapping is correct as a reduction to ordinary QBF. -/
theorem reverses {Q τ : Type} [Finite Q] [Finite τ] (M : PlainMachine Q τ)
    [Coded (Alphabet Q τ)] (r : List Bool → ℕ) (m : List Bool → CNF (Binary ℕ))
    (L : Lang) :
    let f := fun x => encode (quantifiers (Alphabet Q τ) ((r x+1)*(Nat.log 2 (r x)+4)),m x)
    (∀ x, f x ∈ QBF ↔ x ∈ L) → ∀ x, f x ∈ flipped ↔ x ∉ L :=
  fun h x => (opposite M (r x) (m x)).trans (not_congr (h x))

theorem still_hard {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3) :
    flipped ∉ DTIME (power (4 / 3 - ε)) :=
  multitape (fun x h => correct_on_promise x h.1) pos small

/-- The actual translation from an alternating machine adds a direction
bit to each state, and at least its single input tape. -/
abbrev Letters (Z : AlternatingMachine) :=
  Alphabet (Fin Z.states × Bool) (Option (Fin Z.tapes))

theorem at_least (Z : AlternatingMachine) : 62208 ≤ Nat.card (Letters Z) := by
  have hQ : 2 ≤ Nat.card (Fin Z.states × Bool) := by
    rw [Nat.card_prod,Nat.card_fin,show Nat.card Bool = 2 by simp]
    have := Z.start.isLt
    omega
  have hτ : 1 ≤ Nat.card (Option (Fin Z.tapes)) := by rw [Finite.card_option]; omega
  unfold Letters
  rw [alphabet_card]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hQ) (Nat.pow_le_pow_right (by decide : 0 < 3) hτ))
    (Nat.pow_le_pow_right (by decide : 0 < 36) (Nat.add_le_add_right hτ 1))

theorem actual_clause (Z : AlternatingMachine) [Coded (Letters Z)]
    {ps : List (Pattern (Letters Z))} {rows : Triple} {C : Clause (Binary ℕ)}
    (h : C ∈ forbid ps rows) :
    746496 ≤ C.length ∧ 248832 ≤ (C.map Prod.fst).toFinset.card := by
  have := at_least Z
  have := forbid_length _ h
  have := forbid_distinct _ h
  omega

set_option exponentiation.threshold 249000 in
theorem actual_piece (Z : AlternatingMachine) (r : ℕ) :
    letI : Coded (Letters Z) := .ofFinite _
    let m := namePiece (Letters Z) (oneHot Z.plain) r
    (∀ C ∈ m, 746496 ≤ C.length ∧ 248832 ≤ (C.map Prod.fst).toFinset.card) ∧
      2 ^ 248832 ≤ m.length ∧ 2 ^ 124416 ≤ (meanings m).card := by
  letI : Coded (Letters Z) := .ofFinite _
  have onto := oneHot_onto Z.plain
  refine ⟨?_,(Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left 4 (at_least Z))).trans
    (namePiece_many _ _ onto r),
    (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left 2 (at_least Z))).trans
    (namePiece_meanings _ _ onto r)⟩
  intro C hC
  obtain ⟨_,_,emitted⟩ := namePiece_raw (Letters Z) (oneHot Z.plain) r C hC
  exact actual_clause Z emitted

#print axioms correct_on_alternating
#print axioms correct_on_promise
#print axioms off_prefix
#print axioms opposite
#print axioms reverses
#print axioms still_hard
#print axioms at_least
#print axioms actual_clause
#print axioms actual_piece
end SizeDepth.Strict
