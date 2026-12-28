import LovaszSchrijver.Circuits.ToNodes

noncomputable section
open Filter LSLowerBound
namespace Penalty

/-- Every strict comparison has a row witness for the box problem,
simultaneously over any finite domain, before imposing the upper box. -/
theorem witnesses {k : ℕ} (P : Program k) {I : Type} [Finite I] (w : I → Fin k → EReal) :
    ∀ᶠ L in atTop, ∀ i, ∃ p, ∀ j, P.maximum (w j) < P.maximum (w i) →
      P.Feasible (fun l => clip L (w i l)) p ∧ (∀ l, 1-L ≤ clip L (w i l)) ∧
      P.maximum (w j) < (↑(P.objective (fun l => clip L (w i l)) p) : EReal) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [P.eventually_beats (w i) (fun j => P.maximum (w j))] with L h
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun j lt => ?_⟩
  obtain ⟨feas, low, beats⟩ := hp j lt
  exact ⟨feas, low, (le_clip L lt.ne_top).trans_lt (EReal.coe_lt_coe_iff.mpr beats)⟩

/-- The new lower inequalities rule out all spurious zero-slack points,
including the mixed (-infinity,+infinity) corner. -/
theorem zero_slack {k : ℕ} (P : Program k) (w : Fin k → EReal) (L : ℝ)
    (p : Fin P.unknowns → ℝ) (h : P.Feasible (fun l => clip L (w l)) p)
    (low : ∀ l, 1-L ≤ clip L (w l)) :
    (↑(P.objective (fun l => clip L (w l)) p) : EReal) ≤ P.maximum w := by
  refine P.le_maximum (fun l => clip_le L ?_) h
  intro bot
  have := low l
  rw [bot, clip_bot] at this
  linarith

/-- One price suffices for all triples of a lower input, a higher input
and a vertex of the lower input's bounded polytope. -/
theorem common_price {I : Type} [Finite I] (value slack target : I → ℝ)
    (hs : ∀ i, 0 ≤ slack i) (strict : ∀ i, slack i = 0 → value i < target i) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, value i - K * slack i < target i := by
  obtain ⟨k, hk⟩ := Finite.exists_le fun i => (value i - target i) / slack i
  refine ⟨max k 0 + 1, by positivity, fun i => ?_⟩
  rcases (hs i).eq_or_lt with h|h
  · simpa [← h] using strict i h.symm
  · have r : (value i - target i) / slack i < max k 0 + 1 :=
      (hk i).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))
    linarith [(div_lt_iff₀ h).mp r]

/-- Recoding is one monotone gate, even when equal true values give
different auxiliary optima. The default is a finite lower bound. -/
theorem recode {I : Type} [Finite I] (score target : I → ℝ)
    (h : ∀ i j, target i < target j → score i < score j) :
    ∃ f : EReal → EReal, Monotone f ∧ (∀ i, f ↑(score i) = ↑(target i)) ∧
      ∀ a, f a ≠ ⊥ ∧ f a ≠ ⊤ := by
  obtain ⟨lo, hlo⟩ := Finite.exists_ge target
  obtain ⟨hi, hhi⟩ := Finite.exists_le target
  let S (a : EReal) := insert (lo : EReal) {b : EReal | ∃ i, (score i : EReal) ≤ a ∧ b = ↑(target i)}
  refine ⟨fun a => sSup (S a), fun a b le => sSup_le_sSup ?_, fun i => ?_, fun a => ?_⟩
  · rintro x (rfl | ⟨i, hx, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Or.inr ⟨i, hx.trans le, rfl⟩
  · refine le_antisymm (sSup_le ?_) (le_sSup (Or.inr ⟨i, le_rfl, rfl⟩))
    rintro x (rfl | ⟨j, hj, rfl⟩)
    · exact EReal.coe_le_coe_iff.mpr (hlo i)
    · exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun gt => (h i j gt).not_ge (EReal.coe_le_coe_iff.mp hj))
  · have lb : (lo : EReal) ≤ sSup (S a) := le_sSup (Set.mem_insert _ _)
    have ub : sSup (S a) ≤ (↑(max lo hi) : EReal) := by
      refine sSup_le ?_
      rintro x (rfl | ⟨j, _, rfl⟩)
      · exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
      · exact EReal.coe_le_coe_iff.mpr ((hhi j).trans (le_max_right _ _))
    exact ⟨((EReal.bot_lt_coe _).trans_le lb).ne', (ub.trans_lt (EReal.coe_lt_top _)).ne⟩

theorem sizes (a b k : ℕ) :
    (a+b+k+1) + (b+1) + 2*k ≤ 3*(1+k+a+b) ∧
    1+k+(a+b+k+1)+(b+1)+1 ≤ 4*(1+k+a+b) := by omega

#print axioms witnesses
#print axioms zero_slack
#print axioms common_price
#print axioms recode
#print axioms sizes
end Penalty
