import Base

/- A global deletion behaves differently from a punctured neighbourhood basis.
   First lower the northern cone to the equator, fixing the southern cone.
   Then contract that cone by straight lines to its tip. -/
noncomputable section
namespace Audit142
open FourSphere FourSphere.SimplicialComplex Set unitInterval

variable {K : SimplicialComplex}

private theorem below_pole (ne : K.space.Nonempty) (x : K.suspension.space)
    (hx : x ≠ pole K ne) : x.1 0 < 1 := by
  have diff : x.1 ≠ withPoles 1 0 0 := fun e => hx (Subtype.ext e)
  obtain ⟨a, b, y, _, ⟨_, hb, le, _⟩, eq⟩ := (mem_suspension ne).1 x.2
  rw [← eq] at diff ⊢
  change a < 1
  by_contra! ge
  have ha : a = 1 := by linarith
  have hz : b = 0 := by linarith
  exact diff (by simp [ha, hz])

private def lowerCone (t : ℝ) (x : ℕ → ℝ) : ℕ → ℝ :=
  withPoles ((1 - t) * x 0) (x 1) (((1 - (1 - t) * x 0) / (1 - x 0)) • fun v => x (v + 2))

private theorem lowerCone_mem (ne : K.space.Nonempty) {x : ℕ → ℝ} (hx : x ∈ K.suspension.space)
    (low : x 0 < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    lowerCone t x ∈ K.suspension.space ∧ lowerCone t x 0 < 1 := by
  obtain ⟨a, b, y, hy, ⟨ha, hb, le, poles⟩, rfl⟩ := (mem_suspension ne).1 hx
  change a < 1 at low
  have dec : (1 - t) * a ≤ a := by linarith [mul_nonneg ht.1 ha]
  have rest : ((1 - (1 - t) * a) / (1 - a)) * (1 - a - b) = 1 - (1 - t) * a - b := by
    rcases poles with rfl | rfl
    · simp
    · simp only [sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr low.ne')]
  refine ⟨(mem_suspension ne).2 ⟨(1 - t) * a, b, y, hy,
    ⟨mul_nonneg (sub_nonneg.mpr ht.2) ha, hb, by linarith, poles.imp_left (fun h => by rw [h, mul_zero])⟩, ?_⟩,
    lt_of_le_of_lt dec low⟩
  change withPoles ((1 - t) * a) b ((1 - (1 - t) * a - b) • y) =
    withPoles ((1 - t) * a) b (((1 - (1 - t) * a) / (1 - a)) • ((1 - a - b) • y))
  rw [smul_smul, rest]

private def toSouth (t : ℝ) (x : ℕ → ℝ) : ℕ → ℝ :=
  withPoles 0 (t + (1 - t) * x 1) ((1 - t) • fun v => x (v + 2))

private theorem toSouth_mem (ne : K.space.Nonempty) {x : ℕ → ℝ} (hx : x ∈ K.suspension.space)
    (hz : x 0 = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : toSouth t x ∈ K.suspension.space := by
  obtain ⟨a, b, y, hy, ⟨_, hb, le, _⟩, rfl⟩ := (mem_suspension ne).1 hx
  change a = 0 at hz
  subst a
  have rest : (1 - t) * (1 - 0 - b) = 1 - 0 - (t + (1 - t) * b) := by ring
  refine (mem_suspension ne).2 ⟨0, t + (1 - t) * b, y, hy,
    ⟨le_rfl, add_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr ht.2) hb),
     rest ▸ mul_nonneg (sub_nonneg.mpr ht.2) le, .inl rfl⟩, ?_⟩
  change withPoles 0 (t + (1 - t) * b) ((1 - 0 - (t + (1 - t) * b)) • y) =
    withPoles 0 (t + (1 - t) * b) ((1 - t) • ((1 - 0 - b) • y))
  rw [smul_smul, rest]

/-- Deleting just the north pole leaves a contractible space, even for disconnected bases. -/
theorem global_contractible (ne : K.space.Nonempty) :
    ContractibleSpace ↥((Set.univ : Set K.suspension.space) \ {pole K ne}) := by
  let U := (Set.univ : Set K.suspension.space) \ {pole K ne}
  have low (x : U) : x.1.1 0 < 1 := below_pole ne x.1 x.2.2
  let liftPoint (y : ℕ → ℝ) (hy : y ∈ K.suspension.space) (lt : y 0 < 1) : U :=
    ⟨⟨y, hy⟩, mem_univ _, by
      show (⟨y, hy⟩ : K.suspension.space) ≠ pole K ne
      intro eq
      have e : y 0 = 1 := congrArg (fun z : K.suspension.space => z.1 0) eq
      exact lt.ne e⟩
  let first (z : I × U) : U :=
    liftPoint (lowerCone z.1 z.2.1.1) (lowerCone_mem ne z.2.1.2 (low z.2) z.1.2).1
      (lowerCone_mem ne z.2.1.2 (low z.2) z.1.2).2
  have eval (v : ℕ) : Continuous fun x : U => x.1.1 v :=
    (continuous_apply v).comp (continuous_subtype_val.comp continuous_subtype_val)
  have cont : Continuous first := by
    have coord (v : ℕ) : Continuous fun z : I × U => z.2.1.1 v := (eval v).comp continuous_snd
    have time : Continuous fun z : I × U => (z.1 : ℝ) := by fun_prop
    have north : Continuous fun z : I × U => (1 - (z.1 : ℝ)) * z.2.1.1 0 :=
      (continuous_const.sub time).mul (coord 0)
    have ratio : Continuous fun z : I × U => (1 - (1 - (z.1 : ℝ)) * z.2.1.1 0) / (1 - z.2.1.1 0) :=
      (continuous_const.sub north).div (continuous_const.sub (coord 0)) fun z => sub_ne_zero.mpr (low z.2).ne'
    have weights : Continuous fun z : I × U => fun v : ℕ => z.2.1.1 (v + 2) :=
      continuous_pi fun v => coord (v + 2)
    have h : Continuous fun z : I × U => lowerCone z.1 z.2.1.1 :=
      continuous_withPoles north (coord 1) (ratio.smul weights)
    have full : Continuous fun z : I × U => (first z).1 := h.subtype_mk fun z => (first z).1.2
    exact full.subtype_mk fun z => (first z).2
  let mid : C(U, U) := ⟨fun x => first (1, x), cont.comp (.prodMk_right 1)⟩
  have hz (x : U) : (mid x).1.1 0 = 0 := by
    change (1 - (1 : ℝ)) * x.1.1 0 = 0
    simp
  let H : (ContinuousMap.id U).Homotopy mid := {
    toFun := first
    continuous_toFun := cont
    map_zero_left := by
      intro x
      refine Subtype.ext (Subtype.ext ?_)
      change lowerCone 0 x.1.1 = x.1.1
      rw [lowerCone, sub_zero, one_mul, div_self (sub_ne_zero.mpr (low x).ne'), one_smul]
      exact funext fun | 0 | 1 | _ + 2 => rfl
    map_one_left := fun _ => rfl }
  have south_mem : withPoles 0 1 0 ∈ K.suspension.space := by
    obtain ⟨y, hy⟩ := ne
    exact (mem_suspension ⟨y, hy⟩).2 ⟨0, 1, y, hy, by simp, by simp⟩
  let south := liftPoint (withPoles 0 1 0) south_mem zero_lt_one
  let second (z : I × U) : U :=
    liftPoint (toSouth z.1 (mid z.2).1.1) (toSouth_mem ne (mid z.2).1.2 (hz z.2) z.1.2) zero_lt_one
  have cont' : Continuous second := by
    have h : Continuous fun z : I × U => toSouth z.1 (mid z.2).1.1 := by
      have coord (v : ℕ) : Continuous fun z : I × U => (mid z.2).1.1 v :=
        (eval v).comp (mid.continuous.comp continuous_snd)
      have time : Continuous fun z : I × U => (z.1 : ℝ) := by fun_prop
      exact continuous_withPoles continuous_const (time.add ((continuous_const.sub time).mul (coord 1)))
        ((continuous_const.sub time).smul (continuous_pi fun v => coord (v + 2)))
    have full : Continuous fun z : I × U => (second z).1 := h.subtype_mk fun z => (second z).1.2
    exact full.subtype_mk fun z => (second z).2
  let H' : mid.Homotopy (ContinuousMap.const U south) := {
    toFun := second
    continuous_toFun := cont'
    map_zero_left := by
      intro x
      refine Subtype.ext (Subtype.ext ?_)
      change toSouth 0 (mid x).1.1 = (mid x).1.1
      rw [toSouth, sub_zero, one_mul, zero_add, one_smul]
      exact funext fun | 0 => (hz x).symm | 1 | _ + 2 => rfl
    map_one_left := by
      intro x
      refine Subtype.ext (Subtype.ext ?_)
      change toSouth 1 (mid x).1.1 = withPoles 0 1 0
      simp [toSouth] }
  exact (contractible_iff_id_nullhomotopic U).2 ⟨south, ⟨H.trans H'⟩⟩

theorem global_simple (ne : K.space.Nonempty) :
    IsSimplyConnected ((Set.univ : Set K.suspension.space) \ {pole K ne}) := by
  have := global_contractible ne
  exact SimplyConnectedSpace.ofContractible _

#print axioms global_contractible
#print axioms global_simple
end Audit142
end
