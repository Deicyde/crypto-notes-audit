import Original

/- Adapted in part from the restriction embedding and the variance calculation
in Anthropic PBC's Note 151, ParityLeaves.lean and SymmetricFunctions/Survival.lean
(CC0 1.0). The two assumed statements below are explicit parameters of audit_transfer. -/

namespace Majority
open Complexity Finset Filter ParityLeaves

/-- Only the sufficiently large even dimensions from the printed Corollary 8.3. -/
def AuditMiddle : Prop :=
  ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ r : ℕ, N ≤ 2 * r →
    ∀ f : BoolFn (Fin (2 * r)), JumpsAt f r → c * (2 * (r : ℝ)) ^ 2 ≤ Lxor f

/-- Package the same estimate with one constant at every dimension, on arbitrary coordinates. -/
def AuditAll (B : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} {f : BoolFn ι},
    JumpsAt f r → Fintype.card ι = 2 * r → (r : ℝ) ^ 2 ≤ B * Lxor f

theorem audit_extend (h : AuditMiddle) : ∃ B > (0 : ℝ), AuditAll B := by
  obtain ⟨c, pos, N, bound⟩ := h
  refine ⟨c⁻¹ + (N : ℝ) ^ 2, by positivity, ?_⟩
  intro ι _ _ r f jump card
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp; positivity
  have size : (0 : ℝ) ≤ Lxor f := Nat.cast_nonneg _
  by_cases big : N ≤ 2 * r
  · let e := Fintype.equivFinOfCardEq card
    let g := fun y => f (y ∘ e)
    have count (y : Fin (2 * r) → Bool) : ones (y ∘ e) = ones y := by
      rw [ones_eq_card, ones_eq_card, card_filter, card_filter]
      exact e.sum_comp (fun i => if y i then (1 : ℕ) else 0)
    have moved : JumpsAt g r := fun x y hx hy => jump _ _ (by rwa [count]) (by rwa [count])
    have mono : (Lxor g : ℝ) ≤ Lxor f := by
      refine Lxor_subfunction_le f (σ := fun y => y ∘ e) fun S => ⟨S.map e.toEmbedding, true, ?_⟩
      intro y
      simp [parity, sum_map]
    have enough : (r : ℝ) ^ 2 ≤ c⁻¹ * Lxor f := by
      rw [le_inv_mul_iff₀ pos]
      linarith [bound r big g moved, mul_nonneg pos.le (sq_nonneg (r : ℝ))]
    exact enough.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) size)
  · obtain ⟨x, hx⟩ := exists_ones_eq (ι := ι) (k := r - 1) (by omega)
    obtain ⟨y, hy⟩ := exists_ones_eq (ι := ι) (k := r + 1) (by omega)
    have one : (1 : ℝ) ≤ Lxor f := by exact_mod_cast one_le_Lxor (jump x y (by omega) hy)
    have le : (r : ℝ) ≤ N := by exact_mod_cast (by omega : r ≤ N)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) le 2).trans
      ((le_add_of_nonneg_left (inv_nonneg.2 pos.le)).trans (le_mul_of_one_le_right (by positivity) one))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : BoolFn ι} {k r n : ℕ} {B p : ℝ}

/-- The coordinates kept in a restriction need not be consecutively numbered. -/
theorem audit_embed (mid : AuditAll B) (pos : 0 < B) (jump : JumpsAt f k) {ρ : Restriction ι}
    (below : #(fixedTo true ρ) + r ≤ k) (above : #(fixedTo false ρ) + r + k ≤ Fintype.card ι) :
    (r : ℝ) ^ 2 ≤ B * Lxor (f ↾ ρ) := by
  have all : #(free ρ) + #(fixedTo true ρ) + #(fixedTo false ρ) = Fintype.card ι := by
    simp only [free, fixedTo, card_filter, ← sum_add_distrib]
    rw [← card_univ, card_eq_sum_ones]
    exact sum_congr rfl fun i _ => by rcases h : ρ i with _ | _ | _ <;> simp
  obtain ⟨Y, hY, cardY⟩ := exists_subset_card_eq (s := free ρ) (n := 2 * r) (by omega)
  obtain ⟨X, hX, cardX⟩ := exists_subset_card_eq (s := free ρ \ Y) (n := k - r - #(fixedTo true ρ))
    (by rw [card_sdiff_of_subset hY]; omega)
  have onX : ∀ i ∈ X, ρ i = none := fun i hi => mem_free.1 (Finset.mem_sdiff.1 (hX hi)).1
  have onY : ∀ i ∈ Y, ρ i = none := fun i hi => mem_free.1 (hY hi)
  have away : ∀ i ∈ X, i ∉ Y := fun i hi => (Finset.mem_sdiff.1 (hX hi)).2
  have fixed (i : ι) : i ∈ fixedTo true ρ ↔ ρ i = some true := by simp [fixedTo]
  have disjoint : Disjoint (X ∪ fixedTo true ρ) Y := disjoint_left.2 fun i => by rw [mem_union, fixed]; grind
  have consistent (y : Y → Bool) : ρ.fill (embed (X ∪ fixedTo true ρ) Y y) = embed (X ∪ fixedTo true ρ) Y y := by
    funext i
    rcases h : ρ i with _ | b
    · simp [Restriction.fill, h]
    · simp [Restriction.fill, embed, fixed, h, show i ∉ Y by grind, show i ∉ X by grind]
  have count (y : Y → Bool) : ones (embed (X ∪ fixedTo true ρ) Y y) + r = k + ones y := by
    rw [ones_eq_card, card_filter_embed disjoint, univ_inter,
      card_union_of_disjoint (disjoint_left.2 fun i => by rw [fixed]; grind),
      filter_true_of_mem (s := univ) fun _ _ => mem_univ _, ← ones_eq_card]
    omega
  have middle : JumpsAt (fun y : Y → Bool => (f ↾ ρ) (embed (X ∪ fixedTo true ρ) Y y)) r := fun x y hx hy => by
    simp only [Majority.restrict, consistent]
    exact jump _ _ (by have := count x; omega) (by have := count y; omega)
  refine (mid middle (by simpa using cardY)).trans (mul_le_mul_of_nonneg_left ?_ pos.le)
  refine Lxor_subfunction_le _ fun S =>
    ⟨({j : Y | j.1 ∈ S} : Finset Y), decide (#(S ∩ (X ∪ fixedTo true ρ)) % 2 = 0), fun y => ?_⟩
  rw [parity_eq_decide, parity_eq_decide, card_filter_embed disjoint]
  grind

/-- The finite statement used in Lean is logically equivalent to the eventual one in print. -/
theorem audit_equiv : AuditMiddle ↔ QuadraticWithParityLeaves := by
  constructor
  · intro h
    obtain ⟨B, pos, middle⟩ := audit_extend h
    refine ⟨B⁻¹, by positivity, fun n k f _ _ jump => ?_⟩
    dsimp only
    rw [inv_mul_le_iff₀ pos]
    have le := audit_embed middle pos jump (ρ := fun _ => none) (r := min k (n - k))
      (by simp [fixedTo]) (by simp [fixedTo]; omega)
    exact le
  · rintro ⟨c, pos, all⟩
    refine ⟨c / 4, by positivity, 2, fun r large f jump => ?_⟩
    have le := all (2 * r) r f (by omega) (by omega) jump
    simp only [show min r (2 * r - r) = r by omega] at le
    linarith

/-- Both odd and even dimensions. -/
theorem audit_variance (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    ((ℛ (Fin n) p).ex fun ρ => (#(fixedTo b ρ) - (1 - p) * n / 2) ^ 2) ≤ n := by
  let X (_ : Fin n) (a : Option Bool) : ℝ := if a = some b then 1 else 0
  have count (ρ : Restriction (Fin n)) : (#(fixedTo b ρ) : ℝ) = ∑ i, X i (ρ i) := by rw [fixedTo, sum_boole]
  have mean : ((ℛ (Fin n) p).ex fun ρ => ∑ i, X i (ρ i)) = (1 - p) * n / 2 := by
    refine (Law.ex_pi_sum _ univ X).trans ?_
    cases b <;> simp [X, ex_restrictionCell h0 h1] <;> ring
  simp only [count, ← mean]
  refine (Law.variance_pi_sum _ univ X).trans_le
    ((sum_le_sum fun i _ => Law.ex_sub_ex_sq_le _ fun a => ?_).trans (by simp))
  simp only [X]; split_ifs <;> simp

/-- A floor or ceiling at the middle costs at most one bit of imbalance.
There is no need to drop a variable before applying the shrinkage theorem. -/
theorem audit_survival (middle : AuditAll B) (pos : 0 < B) {g : BoolFn (Fin n)}
    (jump : JumpsAt g (n / 2)) (hn : 1 ≤ n) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (p * n) ^ 2 ≤ 8 * B * (ℛ (Fin n) p).ex (fun ρ => Lxor (g ↾ ρ)) + 36 * n := by
  let t := (1 - p) * n / 2
  have each (ρ : Restriction (Fin n)) : (p * n) ^ 2 ≤ 8 * B * Lxor (g ↾ ρ) + 4 +
      16 * ((#(fixedTo true ρ) - t) ^ 2 + (#(fixedTo false ρ) - t) ^ 2) := by
    let a := #(fixedTo true ρ)
    let b := #(fixedTo false ρ)
    let m := max a b
    let s := n / 2 - m
    have radius : (s : ℝ) ^ 2 ≤ B * Lxor (g ↾ ρ) := by
      rcases Nat.eq_zero_or_pos s with zero | large
      · rw [zero]; simp; positivity
      exact audit_embed middle pos jump (by change a + s ≤ _; unfold s m at *; omega)
        (by rw [Fintype.card_fin]; change b + s + n / 2 ≤ n; unfold s m at *; omega)
    have imbalance : (n : ℝ) ≤ 2 * s + 2 * m + 1 := by
      exact_mod_cast (by unfold s; omega : n ≤ 2 * s + 2 * m + 1)
    have le : p * n ≤ 2 * s + 1 + 2 * (m - t) := by unfold t; linarith
    have square := pow_le_pow_left₀ (mul_nonneg h0 (Nat.cast_nonneg _)) le 2
    have dev : (m - t) ^ 2 ≤ (a - t) ^ 2 + (b - t) ^ 2 := by
      rcases le_total a b with ab | ba
      · rw [show m = b from max_eq_right ab]; exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [show m = a from max_eq_left ba]; exact le_add_of_nonneg_right (sq_nonneg _)
    change _ ≤ _ + 16 * ((a - t) ^ 2 + (b - t) ^ 2)
    linarith [sq_nonneg (2 * (s : ℝ) - (1 + 2 * (m - t))), sq_nonneg (1 - 2 * (m - t))]
  have ex := (ℛ (Fin n) p).const_le_ex each
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const] at ex
  unfold t at ex
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [audit_variance (n := n) h0 h1 true, audit_variance (n := n) h0 h1 false]


/-- Keep the constant from the arbitrary middle-layer hypothesis symbolic.
Even at the smallest permitted p the two error terms cost at most half. -/
theorem audit_cancel {x M X : ℝ} (hx : 1 ≤ x) (hB : 0 < B)
    (hM : 0 < M) (hp : 1 / M ≤ p) (hp' : p ≤ 1)
    (large : (16 * B + 72) * M ^ 3 ≤ x)
    (both : (p * x) ^ 2 ≤ 8 * B * (p ^ 2 * X + M) + 36 * x) :
    x ^ 2 ≤ 16 * B * X := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hx0 : 0 < x := by linarith
  have unit := (div_le_iff₀ hM).1 hp
  have oneM : 1 ≤ M := unit.trans (mul_le_of_le_one_left hM.le hp')
  have enough : (16 * B + 72) * x * M ≤ (p * x) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left large (show 0 ≤ p ^ 2 * x by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) unit)
        (show 0 ≤ (16 * B + 72) * x * M by positivity)]
  apply le_of_mul_le_mul_left (a := p ^ 2) _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ B * M by positivity),
    mul_le_mul_of_nonneg_left oneM hx0.le]

/-- All input lengths, including odd ones. Apply shrinkage to the actual majority
function, without assuming one common restriction rate across lengths or formulas. -/
theorem audit_transfer (paper : AuditMiddle) (shrink : ParityShrinkage) : FormulaBound := by
  obtain ⟨B, pos, middle⟩ := audit_extend paper
  obtain ⟨ε₀, hε₀, shrinks⟩ := shrink
  obtain ⟨N, asymp⟩ := eventually_atTop.1
    ((tendsto_gain.eventually_ge_atTop ε₀⁻¹).and (eventually_range_small (A := 16 * B + 72) (by positivity)))
  let C := 16 * B + (N : ℝ) ^ 2 * gain N
  have gn := gain_nonneg N
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C⁻¹, inv_pos.2 cp, fun n => ?_⟩
  rw [mul_assoc, inv_mul_le_iff₀ cp]
  rcases le_or_gt n 1 with tiny | hn
  · rw [gain_eq_zero tiny, mul_zero]; positivity
  have jump : JumpsAt (majority n) (n / 2) :=
    fun x y hx hy => by simp only [majority, ne_eq, decide_eq_decide]; omega
  by_cases large : N ≤ n
  · obtain ⟨hε, size⟩ := asymp n large
    have gain_pos := (inv_pos.2 hε₀).trans_le hε
    obtain ⟨p, hp, h1, upper⟩ := shrinks (gain n)⁻¹ (inv_pos.2 gain_pos)
      (inv_le_of_inv_le₀ hε₀ hε) n (majority n)
    have mpos := Real.rpow_pos_of_pos two_pos ((gain n)⁻¹ ^ (-400000 : ℝ))
    generalize (2 : ℝ) ^ (gain n)⁻¹ ^ (-400000 : ℝ) = M at mpos hp upper size
    have lower := audit_survival middle pos jump (by omega) (le_trans (by positivity) hp) h1
    have comparison := audit_cancel (x := n) (X := L (majority n) / gain n)
      (by exact_mod_cast (by omega : 1 ≤ n)) pos mpos hp h1 size
      (by rw [div_eq_mul_inv]; linarith [mul_le_mul_of_nonneg_left upper pos.le])
    rw [← mul_div_assoc, le_div_iff₀ gain_pos] at comparison
    exact comparison.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _))
  · obtain ⟨x, hx⟩ := exists_ones_eq (ι := Fin n) (k := n / 2 - 1) (by simp; omega)
    obtain ⟨y, hy⟩ := exists_ones_eq (ι := Fin n) (k := n / 2 + 1) (by simp; omega)
    have one : (1 : ℝ) ≤ Lxor (majority n) := by exact_mod_cast one_le_Lxor (jump x y (by omega) hy)
    have le : (n : ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
    refine (mul_le_mul (pow_le_pow_left₀ n.cast_nonneg le 2) (gain_mono (by omega : n ≤ N)) (gain_nonneg _) (by positivity)).trans ?_
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ 16 * B)).trans
      (le_mul_of_one_le_right cp.le (one.trans (Lxor_le_L _)))

/-- Supply the printed middle-layer hypothesis from the original middle result only. -/
theorem audit_paper : AuditMiddle := by
  refine ⟨1 / (4 * 10 ^ 44), by norm_num, 2, fun r _ f jump => ?_⟩
  linarith [jump.sq_le_Lxor (Fintype.card_fin _)]

theorem audit_bound : FormulaBound := audit_transfer audit_paper parity_shrinkage

end Majority

open Lean in
private def traceProofValues (env : Environment) (root common : Name) : Except String NameSet := do
  let some origin := env.getModuleIdxFor? common | throw "Missing imported proof module"
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut todo := #[root]
  for i in [:50000] do
    let some n := todo[i]? | return seen
    let some info := env.find? n | throw s!"Missing declaration {n}"
    if let some value := info.value? (allowOpaque := true) then
      for dep in value.getUsedConstants do
        if seen.contains dep then continue
        if let some idx := env.getModuleIdxFor? dep then
          if idx != origin then continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `Majority.formula_bound,
    `Majority.audit_transfer,
    `Majority.audit_bound,
    `Majority.audit_equiv]
  let core := [
    `Majority.low_weight_approximation,
    `Majority.exists_small_spectralNorm,
    `Majority.ParityLeaves.bernstein,
    `Majority.ParityLeaves.exists_slow_waves,
    `Majority.ParityLeaves.one_le_spectralNorm_of_jump,
    `Majority.JumpsAt.sq_le_Lxor,
    `Majority.parity_shrinkage,
    `Majority.Parameters.exists_scale_shrinks,
    `Majority.Parameters.exists_good_scale,
    `Majority.Parameters.ex_Lxor_le]
  let old := [
    `Majority.JumpsAt.sq_le_Lxor_restrict,
    `Majority.JumpsAt.le_ex_Lxor_restrict,
    `Majority.exists_rare_variables,
    `Majority.SymmetricFunctions.compare,
    `Majority.SymmetricFunctions.jump_at_middle,
    `Majority.SymmetricFunctions.jump_anywhere,
    `Majority.SymmetricFunctions.jump_near_middle]
  let newSteps := [
    `Majority.audit_survival,
    `Majority.audit_variance,
    `Majority.audit_cancel]
  let early := [
    `Majority.audit_extend,
    `Majority.audit_embed]
  let both := [
    `Majority.eventually_range_small,
    `Majority.tendsto_gain]
  let unused := [
    `Majority.quadratic_with_parity_leaves,
    `Majority.jump_bound,
    `Majority.counting_bound,
    `Majority.most_symmetric_functions]
  let checks := core ++ old ++ newSteps ++ early ++ both ++ unused
  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root `Majority.formula_bound
      | throwError "Incomplete traversal from {root}"
    logInfo m!"{root}"
    for n in checks do
      let expected :=
        if core.contains n then root == `Majority.formula_bound || root == `Majority.audit_bound
        else if old.contains n then root == `Majority.formula_bound
        else if newSteps.contains n then root == `Majority.audit_transfer || root == `Majority.audit_bound
        else if early.contains n then root != `Majority.formula_bound
        else if both.contains n then root != `Majority.audit_equiv
        else false
      unless seen.contains n == expected do throwError "Unexpected proof dependency status for {n} from {root}"
      if seen.contains n then logInfo m!"  {n}"

#print axioms Majority.low_weight_approximation
#print axioms Majority.exists_small_spectralNorm
#print axioms Majority.ParityLeaves.one_le_spectralNorm_of_jump
#print axioms Majority.JumpsAt.sq_le_Lxor
#print axioms Majority.quadratic_with_parity_leaves
#print axioms Majority.parity_shrinkage
#print axioms Majority.formula_bound
#print axioms Majority.jump_bound
#print axioms Majority.counting_bound
#print axioms Majority.most_symmetric_functions
#print axioms Majority.audit_extend
#print axioms Majority.audit_embed
#print axioms Majority.audit_equiv
#print axioms Majority.audit_variance
#print axioms Majority.audit_survival
#print axioms Majority.audit_cancel
#print axioms Majority.audit_transfer
#print axioms Majority.audit_paper
#print axioms Majority.audit_bound
