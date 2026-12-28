namespace CircularFlows
open CircularFlows

variable {V E F : Type} [Fintype E] [Fintype F] {D : Multigraph F E} {H : Multigraph V E}
  {p q k : ℕ}

/-- Scale and round the circulation, preserving the orientation on every edge. -/
theorem round_scaled (pos : 0 < q) {f : E → ℝ} (flow : D.IsFlow f)
    (bounds : ∀ e, 1 ≤ |f e| ∧ |f e| ≤ (p : ℝ)/q - 1) :
    ∃ g : E → ℤ, D.IsFlow g ∧ ∀ e, (q : ℤ) ≤ |g e| ∧ |g e| ≤ (p : ℤ) - q ∧ 0 < f e * g e := by
  have hq : (0:ℝ) < q := by exact_mod_cast pos
  have zero (v) : D.boundary (fun e => (q:ℝ) * f e) v = 0 := by
    rw [D.boundary_const_mul, flow, mul_zero]
  obtain ⟨g, near, same⟩ := D.exists_rounding (h := fun e => (q:ℝ) * f e) (fun v => by rw [zero])
  refine ⟨g, fun v => by exact_mod_cast (same v).trans (zero v), fun e => ?_⟩
  have upper : |(q:ℝ) * f e| ≤ (p:ℝ) - q := by
    rw [abs_mul, abs_of_pos hq]
    have := mul_le_mul_of_nonneg_left (bounds e).2 hq.le
    rwa [mul_sub, mul_div_cancel₀ _ hq.ne', mul_one] at this
  obtain ⟨l,u⟩ := abs_le.mp upper
  obtain ⟨lo,hi⟩ := near e
  have L : -((p : ℤ) - q) ≤ g e := le_trans (Int.le_floor.mpr (by push_cast; exact l)) lo
  have U : g e ≤ (p : ℤ) - q := le_trans hi (Int.ceil_le.mpr (by push_cast; exact u))
  refine ⟨?_, abs_le.mpr ⟨L,U⟩, ?_⟩
  · rw [le_abs]
    obtain left | right := le_abs.mp (bounds e).1
    · exact .inl (le_trans (Int.le_floor.mpr (by push_cast; nlinarith)) lo)
    · have gn : g e ≤ -(q:ℤ) := le_trans hi (Int.ceil_le.mpr (by push_cast; nlinarith [mul_le_mul_of_nonneg_left right hq.le]))
      exact .inr (by omega)
  · obtain left | right := le_abs.mp (bounds e).1
    · have gp : (q:ℤ) ≤ g e := le_trans (Int.le_floor.mpr (by push_cast; nlinarith)) lo
      exact mul_pos (by linarith) (by exact_mod_cast (show 0 < g e by omega))
    · have gn : g e ≤ -(q:ℤ) := le_trans hi (Int.ceil_le.mpr (by push_cast; nlinarith))
      exact mul_pos_of_neg_of_neg (by linarith) (by exact_mod_cast (show g e < 0 by omega))

/-- Only integral differences matter. Taking floors here changes no edge difference. -/
theorem integer_tension (dual : D.IsDualOf H) {g : E → ℤ} (flow : D.IsFlow g) :
    ∃ z : V → ℤ, ∀ e, g e = z (H.tail e) - z (H.head e) := by
  obtain ⟨x,hx⟩ := (dual (fun e => (g e : ℝ))).mp
    (fun v => by rw [D.boundary_intCast, flow, Int.cast_zero])
  refine ⟨fun v => ⌊x v⌋, fun e => ?_⟩
  have eq : x (H.tail e) = x (H.head e) + g e := by linarith [hx e]
  dsimp only
  rw [eq, Int.floor_add_intCast]
  ring

theorem labels_iff_flow (dual : D.IsDualOf H) (loopless : H.IsLoopless) (pos : 0 < q) (two : 2*q ≤ p) :
    Labelled H.toSimpleGraph p q ↔ D.HasCircularFlow ((p:ℝ)/q) := by
  have hq : (0:ℝ) < q := by exact_mod_cast pos
  constructor
  · rintro ⟨z,hz⟩
    let x := fun v => (z v : ℝ)/q
    refine ⟨(le_div_iff₀ hq).mpr (by exact_mod_cast two), fun e => x (H.tail e) - x (H.head e),
      (dual _).mpr ⟨x,fun _ => rfl⟩, fun e => ?_⟩
    have edge := hz (H.tail e) (H.head e) ⟨⟨e,rfl⟩, loopless e⟩
    dsimp only [x]
    rw [← sub_div, abs_div, abs_of_pos hq, le_div_iff₀ hq, one_mul, div_le_iff₀ hq, sub_mul,
      div_mul_cancel₀ _ hq.ne', one_mul]
    exact_mod_cast edge
  · rintro ⟨-, f, flow, bounds⟩
    obtain ⟨g,fg,bg⟩ := round_scaled pos flow bounds
    obtain ⟨z,hz⟩ := integer_tension dual fg
    refine ⟨z, fun u v ⟨⟨e, ends⟩, _⟩ => ?_⟩
    have same : |z u - z v| = |g e| := by
      obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := H.ends_eq_iff.mp ends
      exacts [by rw [hz], by rw [hz, abs_sub_comm]]
    rw [same]
    exact ⟨(bg e).1, (bg e).2.1⟩

theorem cycle_iff_flow (dual : D.IsDualOf H) (loopless : H.IsLoopless) (pos : 1 ≤ k) :
    Nonempty (H.toSimpleGraph →g SimpleGraph.cycleGraph (2*k+1)) ↔ D.HasCircularFlow (2 + 1/(k:ℝ)) := by
  rw [← labels_iff_cycle pos, labels_iff_flow dual loopless pos (by omega)]
  have h : (0:ℝ) < k := by exact_mod_cast pos
  congr 1
  push_cast
  field_simp

theorem cycle_iff_orientation (dual : D.IsDualOf H) (loopless : H.IsLoopless) (pos : 1 ≤ k) :
    Nonempty (H.toSimpleGraph →g SimpleGraph.cycleGraph (2*k+1)) ↔ D.HasModuloOrientation (2*k+1) :=
  (cycle_iff_flow dual loopless pos).trans (orientation_iff_circular F E D k pos).symm

end CircularFlows
