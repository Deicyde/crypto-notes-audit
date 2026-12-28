import LovaszSchrijver.Circuits.ToNodes

noncomputable section
open LSLowerBound Matrix
namespace FiniteGate

/-- Maximize p subject to 0 ≤ p ≤ 1 + u + 2v. -/
def lastGate : Program 2 :=
  ⟨1, 1, !![1], ![1], ![1], !![1, 2], !![0, 0],
    by intro i j; fin_cases i <;> fin_cases j <;> norm_num,
    by intro i j; fin_cases i <;> fin_cases j <;> norm_num⟩

theorem finite (a b : ℝ) (ok : 0 ≤ 1+a+2*b) :
    lastGate.maximum ![(a : EReal), (b : EReal)] = ((1+a+2*b : ℝ) : EReal) := by
  unfold lastGate Program.maximum
  dsimp only
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨w, p, le, _, h, rfl⟩
    have h0 : w 0 ≤ a := EReal.coe_le_coe_iff.mp (le 0)
    have h1 : w 1 ≤ b := EReal.coe_le_coe_iff.mp (le 1)
    have r := h (0 : Fin 1)
    apply EReal.coe_le_coe_iff.mpr
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Pi.add_apply] at r ⊢
    norm_num at r ⊢
    linarith
  · refine le_sSup ⟨![a,b], ![1+a+2*b], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; change Fin 1 at i; fin_cases i; exact ok
    · intro i; change Fin 1 at i; fin_cases i
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Pi.add_apply]
      norm_num <;> linarith
    · simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Pi.add_apply]
      norm_num

theorem blocked (v : EReal) : lastGate.maximum ![⊥,v] = ⊥ := by
  apply eq_bot_iff.mpr
  refine sSup_le ?_
  rintro _ ⟨w, _, le, _⟩
  exact absurd (le 0) (not_le.mpr (EReal.bot_lt_coe _))

theorem unbounded : lastGate.maximum ![0,⊤] = ⊤ := by
  by_contra h
  obtain ⟨r, hr, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
  have ha : 0 ≤ |r| := abs_nonneg r
  have hb := le_abs_self r
  have ex : (↑(1+(0:ℝ)+2*|r|) : EReal) ≤ lastGate.maximum ![0,⊤] := by
    rw [← finite 0 |r| (by linarith)]
    apply sSup_le_sSup
    rintro _ ⟨w,p,le,hp,hf,rfl⟩
    refine ⟨w,p,?_,hp,hf,rfl⟩
    intro i
    exact (le i).trans (by fin_cases i <;> simp)
  exact (EReal.coe_lt_coe_iff.mp (ex.trans_lt hr)).not_ge (by linarith)

theorem reversal (L : ℝ) (h : 0 < L) :
    lastGate.maximum ![⊥,⊤] < lastGate.maximum ![0,0] ∧
    lastGate.maximum ![0,0] < lastGate.maximum ![(↑(clip L ⊥) : EReal),↑(clip L ⊤)] := by
  have base := finite 0 0 (by norm_num)
  simp only [EReal.coe_zero] at base
  rw [blocked, base, finite _ _ (by simp only [clip_top,clip_bot]; linarith)]
  exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by simp only [clip_top,clip_bot]; linarith)⟩

#print axioms finite
#print axioms blocked
#print axioms unbounded
#print axioms reversal
end FiniteGate
