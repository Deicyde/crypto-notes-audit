import Init

namespace TerminalSlots

/-- A deletion starts with at least h witnesses in every block. -/
theorem protect {ι : Type} [DecidableEq ι] (count : ι → Nat) (b : ι) (h : Nat)
    (ready : ∀ j, h ≤ count j) (positive : 0 < h) :
    (∀ j, h ≤ count j - (if j = b then 1 else 0)) ↔ h < count b := by
  constructor
  · intro ok
    have hb := ok b
    rw [ite_eq_left (show b = b from rfl)] at hb
    omega
  · intro large j
    by_cases e : j = b
    · subst j
      rw [ite_eq_left (show b = b from rfl)]
      omega
    · rw [ite_eq_right e, Nat.sub_zero]
      exact ready j

/-- A single extra one cannot ruin the selected light block.
    The terminal comparison identifies a tail slot exactly. -/
theorem terminal (h : Nat) (two : 2 ≤ h) (inCut inTail : Bool) :
    inCut.toNat < h ∧ decide (h ≤ h-1 + inTail.toNat) = inTail := by
  cases inCut <;> cases inTail <;> simp <;> omega

/-- For any fixed outside information, a guess based on an invariant record
    can be correct for at most one assignment of the swap bits. -/
theorem unique {I T : Type} (h : Nat) (two : 2 ≤ h)
    (transcript : (I → Bool) → T) (same : ∀ u v, transcript u = transcript v)
    (guess : T → I → Bool) (u v : I → Bool)
    (a : ∀ i, guess (transcript u) i = decide (h ≤ h-1 + (u i).toNat))
    (b : ∀ i, guess (transcript v) i = decide (h ≤ h-1 + (v i).toNat)) :
    u = v := by
  funext i
  have au := (a i).trans (terminal h two false (u i)).2
  have bv := (b i).trans (terminal h two false (v i)).2
  rw [same u v] at au
  exact au.symm.trans bv

#print axioms protect
#print axioms terminal
#print axioms unique
end TerminalSlots
