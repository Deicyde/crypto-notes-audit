import Estimate
import Clamped
import Digits

namespace Clamped147
open Finset Real ParityThreshold Complexity Digits147

/-- The unrestricted optimum may be supplied as a parameter. -/
theorem criterion {n d L : ℕ} (hn : 3 ≤ n) (hd : 2 ≤ d)
    (attain : InSize .threshold (parity n) L)
    (least : ∀ s, InSize .threshold (parity n) s → L ≤ s) :
    (∀ s, InSizeDepth .threshold (parity n) s d → bound n d < (s:ℝ)) ↔
      d < L ∨ bound n d < (L:ℝ) := by
  constructor
  · intro h
    rcases lt_or_ge d L with a|a
    · exact .inl a
    · exact .inr (h L (attain.depth.mono le_rfl a))
  · intro h s computes
    have le := least s computes.size
    rcases h with small|low
    · exact size_lower_bound computes hn hd (by omega)
    · exact low.trans_le (Nat.cast_le.mpr le)

/-- A one-gate digit at each level. -/
theorem params (k : ℕ) : span (List.replicate k 1) = 2^(k+1) ∧
    (List.replicate k 1).sum = k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [List.replicate_succ,span,ih.1,List.sum_cons,ih.2,pow_succ 2 (k+1)]
    exact ⟨rfl,Nat.add_comm _ _⟩

theorem digits {n s : ℕ} (positive : 0 < s) (space : n < 2^s) :
    InSizeDepth .threshold (parity n) s s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  obtain ⟨f,circuit,correct⟩ := window (List.replicate k 1) n 0
  have eq : f = parity n := by
    funext x
    have c : #{i | x i} ≤ n := by simpa using (card_le_univ {i | x i})
    rw [correct,Nat.zero_add,Nat.sub_zero,(params k).1,min_eq_left (by omega)]
    rfl
  rw [eq,(params k).2,List.length_replicate] at circuit
  exact circuit.mono_gates smallWeights.threshold

theorem three_min : InSize .threshold (parity 3) 2 ∧
    ∀ s, InSize .threshold (parity 3) s → 2 ≤ s :=
  ⟨(digits (by decide) (by decide)).size, fun _ h => two_le_depth h.depth (by decide)⟩

theorem three_exact {d : ℕ} (hd : 2 ≤ d) :
    (∀ s, InSizeDepth .threshold (parity 3) s d → bound 3 d < (s:ℝ)) ↔ d ≤ 200001 := by
  rw [criterion (by decide) hd three_min.1 three_min.2]
  constructor
  · intro h
    by_contra! bad
    exact (large (n := 3) (s := 2) (d := d) (by decide) (by omega)).not_ge
      ((h.resolve_left (by omega)).le)
  · intro h
    right
    exact_mod_cast below hd h

theorem every_width {n d : ℕ} (hn : 3 ≤ n)
    (hd : 100000 * Nat.clog 2 (n+1) + 2 ≤ d) :
    ∃ s, InSizeDepth .threshold (parity n) s d ∧ (s:ℝ) < bound n d := by
  have space : n < 2 ^ Nat.clog 2 (n+1) := Nat.le_pow_clog (by decide) _
  have pos : 0 < Nat.clog 2 (n+1) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at space
    omega
  exact ⟨_, (digits pos space).mono le_rfl (by omega), large hn hd⟩

#print axioms criterion
#print axioms params
#print axioms digits
#print axioms three_min
#print axioms three_exact
#print axioms every_width
end Clamped147
