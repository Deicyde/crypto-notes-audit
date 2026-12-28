variable {Ω : Type} [Fintype ι] [Fintype Ω]

theorem full (q : Fin 3 → Ω → ι) (size : card ι ≤ card Ω)
    (inj : ∀ h, Injective (q h)) (i : ι) :
    card Ω = card ι ∧ ∀ h, ∃! ω, q h ω = i := by
  have eq := le_antisymm (Fintype.card_le_of_injective _ (inj 0)) size
  refine ⟨eq, fun h => ?_⟩
  obtain ⟨ω, hw⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj h, eq⟩).2 i
  exact ⟨ω, hw, fun v hv => inj h (hv.trans hw.symm)⟩

theorem no_avoid (q : Fin 3 → Ω → ι) (size : card ι ≤ card Ω)
    (inj : ∀ h, Injective (q h)) (i : ι) (avoid : ∀ ω, q 0 ω ≠ i) : False := by
  obtain ⟨ω, eq, _⟩ := (full q size inj i).2 0
  exact avoid ω eq

/-- One cyclic ordering on every punctured line, fixing the target. -/
theorem schedule (C : Set (ι → A)) (σ : ι → Equiv.Perm ι)
    (fixed : ∀ i, σ i i = i)
    (recover : ∀ i j, j ≠ i → ∀ x ∈ C, ∀ y ∈ C,
      x j = y j → x (σ i j) = y (σ i j) → x (σ i (σ i j)) = y (σ i (σ i j)) → x i = y i) :
    HasChecks 3 (card ι) C := by
  intro i
  let q : Fin 3 → ι → ι := ![id, σ i, (σ i) ∘ (σ i)]
  refine ⟨ι, inferInstance, q, le_rfl, ?_, ?_⟩
  · intro h
    fin_cases h
    · exact injective_id
    · exact (σ i).injective
    · exact (σ i).injective.comp (σ i).injective
  intro j x hx y hy h
  by_cases he : j = i
  · subst j
    have h1 : x (σ i i) = y (σ i i) := h 1
    rwa [fixed] at h1
  exact recover i j he x hx y hy (h 0) (h 1) (h 2)

variable {F : Type} [Field F]
/-- Put the target at infinity on the line. Its coefficient is a. -/
theorem leading (a b c x y z : F) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (hx : a*x^2+b*x+c = 0) (hy : a*y^2+b*y+c = 0) (hz : a*z^2+b*z+c = 0) :
    a = 0 := by
  have h : a * ((x-y)*(y-z)*(x-z)) = 0 := by
    calc
      _ = (a*x^2+b*x+c)*(y-z) + (a*y^2+b*y+c)*(z-x) + (a*z^2+b*z+c)*(x-y) := by ring
      _ = 0 := by rw [hx,hy,hz]; ring
  exact (mul_eq_zero.mp h).resolve_right
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr yz)) (sub_ne_zero.mpr xz))

/-- The three non-target values must each have nonzero influence. -/
theorem influence (a b c y z : F) (yz : y ≠ z)
    (hy : a*y^2+b*y+c = 0) (hz : a*z^2+b*z+c = 0) (ha : a = 0) :
    b = 0 ∧ c = 0 := by
  subst a
  simp only [zero_mul,zero_add] at hy hz
  have h : b*(y-z) = 0 := by rw [mul_sub, eq_neg_of_add_eq_zero_left hy, eq_neg_of_add_eq_zero_left hz, sub_self]
  have hb := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr yz)
  exact ⟨hb, by simpa [hb] using hy⟩

theorem parity (a b c w : F) (two : (2:F) = 0) (root : w^2 + w + 1 = 0) :
    c + (a+b+c) + (a*w^2+b*w+c) + (a*(w^2)^2+b*w^2+c) = 0 := by
  calc
    _ = a * ((w^2+w+1)^2 - 2*(w^3+w^2+w)) + b*(w^2+w+1) + 2*(2*c) := by ring
    _ = 0 := by rw [root,two]; ring

open Finset

/-- Multiply all overlap probabilities by n*m. A printed triple has
mass n and each occurrence of a scheduled triple contributes mass m. -/
theorem overlap {X : Type} [DecidableEq X] (T : Finset X) (f : Ω → X)
    (out : ∃ s, f s ∉ T) :
    (∑ x ∈ T, min (card Ω) (T.card * #{s : Ω | f s = x})) ≤
      min ((card Ω - 1) * card Ω) ((card Ω - 1) * T.card) := by
  classical
  let M := univ.filter fun s => f s ∈ T
  have fewer : M.card ≤ card Ω - 1 := by
    obtain ⟨s, hs⟩ := out
    have strict : M ⊂ univ := by
      refine ⟨subset_univ _, fun h => hs ?_⟩
      exact (mem_filter.mp (h (mem_univ s))).2
    have z := card_lt_card strict
    rw [card_univ] at z
    omega
  apply le_min
  · let I := M.image f
    have small : I.card ≤ card Ω - 1 := le_trans card_image_le fewer
    have sub : I ⊆ T := by
      intro x hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hs).2
    rw [← sum_subset sub (fun x hx h => by
      have empty : (univ.filter fun s => f s = x) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro s hs
        have he := (mem_filter.mp hs).2
        exact h (mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, he ▸ hx⟩, he⟩)
      simp [empty])]
    refine le_trans (sum_le_sum (fun x _ => min_le_left _ _)) ?_
    simpa using Nat.mul_le_mul_right (card Ω) small
  · have total : (∑ x ∈ T, #{s : Ω | f s = x}) = M.card := by
      simp only [card_filter]
      rw [sum_comm]
      simp [M, -sum_boole, card_filter]
    refine le_trans (sum_le_sum (fun x _ => min_le_right _ _)) ?_
    rw [← mul_sum, total, mul_comm]
    exact Nat.mul_le_mul_right _ fewer

theorem probability (n : ℝ) (hn : 13 ≤ n) :
    3 / n < 3 / (n-1) ∧ 3 * (n/10) / (n-1) ≤ 13/40 ∧ (13:ℝ)/40 < 1/3 := by
  refine ⟨?_,?_,by norm_num⟩
  · exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  · rw [div_le_iff₀ (by linarith : 0 < n-1)]; linarith

/-- A quadratic separates the target from an off-line triple as soon as
two linear forms cover the triple while avoiding the target. -/
theorem separate (l h : ι → F) (i a b c : ι) (ha : l a = 0) (hb : l b = 0)
    (hc : h c = 0) (hi : l i ≠ 0) (hj : h i ≠ 0) :
    let Q := fun x => l x * h x
    Q a = 0 ∧ Q b = 0 ∧ Q c = 0 ∧ Q i ≠ 0 := by
  simp [ha,hb,hc,hi,hj]

/-- A tangent bound for the chance of hitting an error on one line.
For z ≥ 1 the right side already exceeds one. -/
theorem tangent (z p : ℝ) (hp : p ≤ 1) (safe : z ≤ 1 → 1-p ≥ (1-z)^3) :
    p ≤ 271/1000 + (243/100)*(z-1/10) := by
  by_cases h : z ≤ 1
  · have eq : (1-z)^3 - (729/1000 - (243/100)*(z-1/10)) =
        (z-1/10)^2 * (14/5-z) := by ring
    have nn := mul_nonneg (sq_nonneg (z-1/10)) (show 0 ≤ 14/5-z by linarith)
    linarith [safe h]
  · linarith

theorem available (n m : ℕ) (nlarge : 10303 ≤ n) (budget : 10*m ≤ n) :
    7*m ≤ n-7 := by omega

theorem average_ratio (n q m : ℝ) (hn : 10303 ≤ n) (hq : 101 ≤ q) (hm : 10*m ≤ n) :
    m*q / ((n-1)*(q-2)) ≤ 103/1000 := by
  rw [div_le_iff₀ (mul_pos (by linarith : 0 < n-1) (by linarith : 0 < q-2))]
  have prod := mul_nonneg (show 0 ≤ n-10303 by linarith) (show 0 ≤ q-101 by linarith)
  linarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ q by linarith)]

theorem gap (n m p z : ℝ) (hn : 10303 ≤ n) (hm : n < 10*(m+1)) (hz : z ≤ 103/1000)
    (h : p ≤ 271/1000 + (243/100)*(z-1/10)) : p + 1/50 < 3*m/n := by
  rw [lt_div_iff₀ (by linarith : 0 < n)]
  have b : p + 1/50 ≤ 299/1000 := by linarith
  linarith [mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ n)]

#print axioms separate
#print axioms tangent
#print axioms available
#print axioms average_ratio
#print axioms gap
#print axioms full
#print axioms no_avoid
#print axioms schedule
#print axioms leading
#print axioms influence
#print axioms parity
#print axioms overlap
#print axioms probability
end Check205
