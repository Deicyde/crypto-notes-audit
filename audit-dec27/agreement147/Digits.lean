import ParityThreshold.Parity.Counting

/- Fixed gate widths followed by one last threshold. The count may lie
   outside the target interval. We determine the output there as well. -/
noncomputable section
namespace Digits147
open Finset Complexity ParityThreshold

def span : List ℕ → ℕ
  | [] => 2
  | w :: ws => span ws * (w+1)

theorem positive (ws : List ℕ) : 0 < span ws := by
  induction ws with
  | nil => exact Nat.zero_lt_succ _
  | cons w ws ih => exact Nat.mul_pos ih (Nat.zero_lt_succ _)

theorem even (ws : List ℕ) : Even (span ws) := by
  induction ws with
  | nil => exact ⟨1,rfl⟩
  | cons w ws ih => exact ih.mul_right _

/-- The real residual z yields digit r after saturation into [0,B-1].
    Only integer residuals will be needed in the application. -/
structure Clip (B r : ℕ) (z : ℝ) : Prop where
  lt : r < B
  lower : 0 < r → (r : ℝ) ≤ z
  upper : r + 1 < B → z ≤ (r : ℝ)

variable {b r w : ℕ} {z : ℝ}

theorem Clip.test (h : Clip (b*(w+1)) r z) (hb : 0 < b) (t : Fin w) :
    (((t.val+1)*b : ℕ) : ℝ) ≤ z ↔ t.val < r/b := by
  have low : 0 < (t.val+1)*b := Nat.mul_pos (Nat.succ_pos _) hb
  have high : (t.val+1)*b < b*(w+1) := by
    rw [Nat.mul_comm b]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hb
  change _ ↔ t.val+1 ≤ r/b
  rw [Nat.le_div_iff_mul_le hb]
  constructor
  · intro le
    by_contra! bad
    have h' : z ≤ (r : ℝ) := h.upper (by omega)
    exact (not_le_of_gt (Nat.cast_lt.mpr bad)) (le.trans h')
  · intro le
    exact (Nat.cast_le.mpr le).trans (h.lower (by omega))

theorem Clip.remaining (h : Clip (b*(w+1)) r z) (hb : 0 < b) :
    Clip b (r % b) (z - (r/b : ℕ) * (b : ℝ)) := by
  have e := Nat.div_add_mod r b
  have eq : ((r/b : ℕ) : ℝ) * b + (r % b : ℕ) = (r : ℝ) := by
    rw [mul_comm]
    exact_mod_cast e
  have d : r / b < w+1 := Nat.div_lt_of_lt_mul h.lt
  refine ⟨Nat.mod_lt _ hb,fun pos => ?_,fun small => ?_⟩
  · have := h.lower (by omega)
    linarith
  · have step := Nat.mul_le_mul_left b (Nat.le_of_lt_succ d)
    have := h.upper (by rw [Nat.mul_succ]; omega)
    linarith

variable {ι : Type} [Fintype ι]
def update (u : ι → ℤ) (b w : ℕ) : ι ⊕ Fin w → ℤ :=
  Sum.elim u fun _ => -(b : ℤ)

theorem subtract {u : ι → ℤ} {x : ι → Bool} {c : ℝ}
    (h : Clip (b*(w+1)) r (weightedSum (u ·) x - c)) (hb : 0 < b) :
    weightedSum (fun i => (update u b w i : ℝ))
      (withTests (w+1) b (u ·) c x) =
        weightedSum (u ·) x - (r / b : ℕ) * (b : ℝ) := by
  have digit : r / b < w+1 := Nat.div_lt_of_lt_mul h.lt
  have test (t : Fin w) :
      decide (c + ((t.val+1)*b : ℕ) ≤ weightedSum (u ·) x) = true ↔ t.val < r / b := by
    rw [decide_eq_true_iff,add_comm,← le_sub_iff_add_le]
    exact h.test hb t
  have sum : (∑ t : Fin w, if decide (c + ((t.val+1)*b : ℕ) ≤ weightedSum (u ·) x) then
      (-(b : ℤ) : ℝ) else 0) = -((r / b : ℕ) * (b : ℝ)) := by
    simp_rw [test]
    have range_eq : range (r / b) = {j ∈ range w | j < r / b} := by
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [← sum_range (f := fun j => if j < r/b then (-(b : ℤ) : ℝ) else 0),
      ← sum_filter, ← range_eq]
    simp
  rw [sub_eq_add_neg, ← sum, weightedSum, Fintype.sum_sum_type]
  simp only [weightedSum,withTests,update,Sum.elim_inl,Sum.elim_inr,Int.cast_neg]

theorem sizes {u : ι → ℤ} {W : ℕ} (small : ∑ i, |u i| + b*(w+1) ≤ W) :
    ∑ i, |update u b w i| + b ≤ W := by
  simp only [update,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,abs_neg,
    Int.abs_natCast,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_add,mul_one] at small
  rw [mul_comm (w : ℤ),add_assoc]
  exact small

theorem last {W : ℕ} (u : ι → ℤ) (c : ℝ) (a : ℕ) (small : ∑ i, |u i| ≤ W) :
    ∃ f, InSizeDepth (smallWeights W) f 1 1 ∧
      ∀ x r, Clip 2 r (weightedSum (u ·) x - c) → f x = decide (Odd (a+r)) := by
  by_cases odd : a % 2 = 1
  · have neg : ∑ i, |(-u i)| ≤ W := by simpa using small
    refine ⟨_, inSizeDepth_smallWeights neg (-c), fun x r h => decide_eq_decide.2 ?_⟩
    have eq : weightedSum (fun i => ((-u i : ℤ) : ℝ)) x = -weightedSum (u ·) x := by
      simp only [weightedSum, ← sum_neg_distrib,Int.cast_neg]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp
    rw [eq,neg_le_neg_iff,Nat.odd_iff]
    have lt := h.lt
    constructor
    · intro le
      have zero : r = 0 := by
        by_contra! pos
        have := h.lower (by omega)
        have one : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
        linarith
      omega
    · intro eq'
      have zero : r = 0 := by omega
      have := h.upper (by omega)
      rw [zero,Nat.cast_zero] at this
      linarith
  · refine ⟨_, inSizeDepth_smallWeights small (c+1), fun x r h => decide_eq_decide.2 ?_⟩
    rw [Nat.odd_iff]
    have lt := h.lt
    constructor
    · intro le
      have one : r = 1 := by
        by_contra! ne
        have := h.upper (by omega)
        rw [show r = 0 by omega,Nat.cast_zero] at this
        linarith
      omega
    · intro eq'
      have := h.lower (by omega)
      rw [show r = 1 by omega,Nat.cast_one] at this
      linarith

theorem synth (ws : List ℕ) {W : ℕ} (a : ℕ) (c : ℝ) (u : ι → ℤ) (small : ∑ i, |u i| + span ws ≤ W) :
    ∃ f, InSizeDepth (smallWeights W) f (ws.sum+1) (ws.length+1) ∧
      ∀ x r, Clip (span ws) r (weightedSum (u ·) x - c) → f x = decide (Odd (a+r)) := by
  induction ws generalizing ι with
  | nil => exact last u c a ((le_add_of_nonneg_right (by positivity)).trans small)
  | cons w ws ih =>
    rw [span] at small
    obtain ⟨f, circuit, correct⟩ := ih (update u (span ws) w) (sizes small)
    have tests := withTests_layer (w+1) (span ws) c ((le_add_of_nonneg_right (by positivity)).trans small)
    refine ⟨_, (circuit.comp tests).mono (by simp; omega) (by simp; omega), fun x r h => ?_⟩
    rw [span] at h
    refine (correct _ (r % span ws) ?_).trans (decide_eq_decide.2 ?_)
    · rw [subtract h (positive ws),sub_right_comm]
      exact h.remaining (positive ws)
    · rw [Nat.odd_iff,Nat.odd_iff,Nat.add_mod a (r % _),Nat.add_mod a r,
        Nat.mod_mod_of_dvd r (even ws).two_dvd]

theorem clipCount {B : ℕ} (pos : 0 < B) (k a : ℕ) :
    Clip B (min (k-a) (B-1)) ((k : ℝ) - a) := by
  refine ⟨by omega,fun h => ?_,fun h => ?_⟩
  · rw [le_sub_iff_add_le]
    exact_mod_cast (show min (k-a) (B-1) + a ≤ k by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show k ≤ min (k-a) (B-1) + a by omega)

theorem window (ws : List ℕ) (n a : ℕ) :
    ∃ f, InSizeDepth (smallWeights (n + span ws)) f (ws.sum+1) (ws.length+1) ∧
      ∀ x : Fin n → Bool, f x = decide (Odd (a + min (#{i | x i} - a) (span ws-1))) := by
  obtain ⟨f, circuit, correct⟩ := synth ws (W := n + span ws) a a (fun _ : Fin n => 1) (by simp)
  refine ⟨f,circuit,fun x => correct x _ ?_⟩
  rw [Int.cast_one,weightedSum_one]
  exact clipCount (positive ws) _ _

theorem nine :
    ∃ f, InSizeDepth (smallWeights 1095) f 9 4 ∧
      ∀ x : Fin 999 → Bool, f x = decide (Odd (452 + min (#{i | x i} - 452) 95)) :=
  window [3,3,2] 999 452

theorem exact999 : InSizeDepth (smallWeights 2023) (parity 999) 22 4 := by
  obtain ⟨f,circuit,correct⟩ := window [7,7,7] 999 0
  have eq : f = parity 999 := by
    funext x
    have bound : #{i | x i} ≤ 999 := by simpa using (card_le_univ {i | x i})
    rw [correct, Nat.zero_add,Nat.sub_zero,min_eq_left (by change _ ≤ 1023; omega)]
    rfl
  rw [← eq]
  exact circuit

#print axioms positive
#print axioms even
#print axioms Clip.test
#print axioms Clip.remaining
#print axioms subtract
#print axioms sizes
#print axioms last
#print axioms synth
#print axioms clipCount
#print axioms window
#print axioms nine
#print axioms exact999
end Digits147
