import Original

open Real Filter MvPolynomial
namespace OrDegree

variable (F : Type*) [Field F]

/-- At error one third, a sensitive pair forces positive degree. -/
theorem audit_positive {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → Bool) → Bool} (hf : DependsOnAll f) :
    1 ≤ pdeg F (1 / 3) f := by
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨x, hx⟩ := hf i
  let y := Function.update x i (!x i)
  obtain ⟨p, hp⟩ := pdeg_attained F (ε := 1 / 3) (by norm_num) f
  let ok := fun z (P : MvPolynomial (Fin n) F) => eval (cubePoint z) P = bit (f z)
  have lo (z) : 1 - 1 / 3 ≤ p.pr (ok z) := hp.correct z
  have both : 0 < p.pr (fun P => ok x P ∧ ok y P) :=
    lt_of_lt_of_le (by linarith [lo x, lo y]) (p.le_pr_and (ok x) (ok y))
  obtain ⟨P, hP, h1, h2⟩ := Law.pr_pos_iff.1 both
  by_contra small
  have zero : P.totalDegree = 0 := by have := hp.degree_le P hP; omega
  change eval (cubePoint x) P = bit (f x) at h1
  change eval (cubePoint y) P = bit (f y) at h2
  rw [totalDegree_eq_zero_iff_eq_C.1 zero, eval_C] at h1 h2
  exact hx (bit_injective (h2.symm.trans h1))

/-- A bound valid before taking any limits, including exact powers of two. -/
theorem audit_lower [CharZero F] {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → Bool) → Bool} (hf : DependsOnAll f) :
    √(logb 2 n) ≤ 42000 * (10 + logb 2 (logb 2 n)) * pdeg F (1 / 3) f := by
  let s := Nat.log 2 n + 1
  let t := Nat.log 2 (256 * s) + 1
  have one : 1 ≤ logb 2 n := one_le_logb one_lt_two (by exact_mod_cast hn)
  have hs : (s : ℝ) ≤ 2 * logb 2 n := by
    dsimp [s]
    push_cast
    linarith [natLog_two_le_logb n]
  have ht : (t : ℝ) ≤ 10 + logb 2 (logb 2 n) := by
    have spos : 0 < s := Nat.succ_pos _
    have hh : ((256 * s : ℕ) : ℝ) ≤ (2 : ℝ)^9 * logb 2 n := by push_cast; linarith
    have hlog := (natLog_two_le_logb (256 * s)).trans
      (logb_le_logb_of_le one_lt_two (by positivity) hh)
    rw [logb_mul (by norm_num) (by linarith), logb_two_two_pow] at hlog
    dsimp [t]
    push_cast at hlog ⊢
    linarith
  have r := sqrt_logb_le_pdeg F (n := n) (s := s) (t := t) (by omega)
    (Nat.lt_pow_succ_log_self one_lt_two _) (Nat.lt_pow_succ_log_self one_lt_two _) hf
  have d : (1 : ℝ) ≤ pdeg F (1 / 3) f := by exact_mod_cast audit_positive F hn hf
  apply r.trans
  nlinarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (pdeg F (1 / 3) f))]

/-- An actual function for each integer size, with no asymptotic rounding assumptions. -/
theorem audit_upper {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool, DependsOnAll f ∧ (pdeg F (1 / 3) f : ℝ) ≤ 99 * √(logb 2 n) := by
  have one : 1 ≤ logb 2 n := one_le_logb one_lt_two (by exact_mod_cast hn)
  have root : 1 ≤ √(logb 2 n) := le_sqrt_of_sq_le (by linarith)
  by_cases big : 64 ≤ n
  · let k := Nat.log 2 n
    let r := Nat.sqrt k + 1
    have six : 6 ≤ k := Nat.le_log_of_pow_le one_lt_two (by norm_num; omega)
    have kr : 2 * r ≤ k := by
      dsimp [r]
      by_cases h : Nat.sqrt k ≤ 2
      · omega
      have three : 3 ≤ Nat.sqrt k := by omega
      nlinarith [Nat.sqrt_le' k]
    have room : r * 2 ^ r < n :=
      calc r * 2 ^ r < 2 ^ r * 2 ^ r := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
        _ = 2 ^ (2 * r) := by rw [two_mul, pow_add 2 r r]
        _ ≤ n := Nat.pow_le_of_le_log (by omega) kr
    have fits : n ≤ 2 ^ (r * r) := (Nat.lt_pow_of_log_lt one_lt_two (Nat.lt_succ_sqrt _)).le
    obtain ⟨g, hg, small⟩ := exists_dependsOnAll_pdeg_le F room fits
    have hk : (Nat.sqrt k : ℝ) ≤ √(logb 2 n) :=
      le_sqrt_of_sq_le (le_trans (by exact_mod_cast Nat.sqrt_le' k) (natLog_two_le_logb n))
    refine ⟨g, hg, le_trans (Nat.cast_le (α := ℝ) |>.2 small) ?_⟩
    dsimp [r]
    push_cast
    linarith
  · refine ⟨OR (Fin n), ?_, ?_⟩
    · intro i
      refine ⟨origin, ?_⟩
      rw [OR_origin]
      have h : OR (Fin n) (Function.update origin i (!origin i)) = true :=
        OR_eq_true.2 ⟨i, by simp [origin]⟩
      simp [h]
    · have he : pdeg F (1 / 3) (OR (Fin n)) ≤ Fintype.card (Fin n) :=
        pdeg_le_of_exact (by norm_num) (hasCubeDegreeLE_card _)
      rw [Fintype.card_fin] at he
      have h63 : (pdeg F (1 / 3) (OR (Fin n)) : ℝ) ≤ 63 := by
        exact_mod_cast (show pdeg F (1 / 3) (OR (Fin n)) ≤ 63 by omega)
      linarith

/-- A sufficient threshold with all constants specified. -/
theorem audit_margin {L δ : ℝ} (hL : 1 ≤ L) (hd : 0 < δ) (hm : 10 ≤ logb 2 L)
    (hsize : 1344000 ≤ δ^2 * logb 2 L) : 42000 * (10 + logb 2 L) ≤ L ^ δ := by
  let M := logb 2 L
  have hM : 10 ≤ M := hm
  have hlog : M * log 2 = log L := by
    exact div_mul_cancel₀ _ log_two_pos.ne'
  have h1 : δ * M / 4 ≤ exp (log L * δ / 2) := by
    have h := mul_le_mul_of_nonneg_left half_lt_log_two.le (show 0 ≤ δ * M by nlinarith)
    rw [← hlog]
    linarith [add_one_le_exp (M * log 2 * δ / 2)]
  have h2 := pow_le_pow_left₀ (show 0 ≤ δ * M / 4 by nlinarith) h1 2
  rw [← exp_nat_mul] at h2
  rw [show ((2 : ℕ) : ℝ) * (log L * δ / 2) = log L * δ by push_cast; ring] at h2
  rw [rpow_def_of_pos (by linarith : 0 < L)]
  have h3 : 1344000 * M ≤ (δ ^ 2 * M) * M :=
    mul_le_mul_of_nonneg_right hsize (by linarith)
  change 42000 * (10 + M) ≤ _
  nlinarith only [hM, h2, h3]

theorem audit_threshold [CharZero F] {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hd : 0 < δ)
    (hm : 10 ≤ logb 2 (logb 2 n)) (hs : 1344000 ≤ δ^2 * logb 2 (logb 2 n)) :
    (∀ f : (Fin n → Bool) → Bool, DependsOnAll f → logb 2 n ^ (1/2 - δ) ≤ pdeg F (1/3) f) ∧
    (∃ f : (Fin n → Bool) → Bool, DependsOnAll f ∧ pdeg F (1/3) f ≤ logb 2 n ^ (1/2 + δ)) := by
  have one : 1 ≤ logb 2 n := one_le_logb one_lt_two (by exact_mod_cast hn)
  have pos : 0 < logb 2 n := by linarith
  have big := audit_margin one hd hm hs
  constructor
  · intro f hf
    rw [rpow_sub pos, ← sqrt_eq_rpow, div_le_iff₀ (by positivity)]
    apply (audit_lower F hn hf).trans
    rw [mul_comm (pdeg F (1/3) f : ℝ)]
    exact mul_le_mul_of_nonneg_right big (by positivity)
  · obtain ⟨g, hg, h⟩ := audit_upper F hn
    refine ⟨g, hg, h.trans ?_⟩
    rw [rpow_add pos, ← sqrt_eq_rpow, mul_comm (√(logb 2 n))]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The exact upstream proposition without any of the four eventual estimates. -/
theorem audit_corollary : LeastDegreeOfAnyFunction := by
  intro δ hd
  have ht : Tendsto (fun n : ℕ => logb 2 (logb 2 n)) atTop atTop :=
    (tendsto_logb_atTop one_lt_two).comp ((tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop 10),
    ht.eventually (eventually_ge_atTop (1344000 / δ^2))] with n hn hm hs
  exact audit_threshold ℝ hn hd hm (by
    have h := (div_le_iff₀ (sq_pos_of_pos hd)).1 hs
    simpa only [mul_comm] using h)

end OrDegree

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
  let common := `OrDegree.sqrt_logb_le_pdeg
  let roots := [
    `OrDegree.audit_corollary,
    `OrDegree.least_degree_of_any_function,
    `OrDegree.lower_bound,
    `OrDegree.upper_bound,
    `OrDegree.tight_at_every_error,
    `OrDegree.one_polynomial_at_many_scales,
    `OrDegree.audit_lower,
    `OrDegree.audit_upper]
  let asymptotic := [
    `OrDegree.eventually_le_pdeg,
    `OrDegree.eventually_exists_pdeg_le,
    `OrDegree.eventually_sqrt_div_le_pdeg,
    `OrDegree.eventually_exists_pdeg_le_sqrt]
  let finite := [
    `OrDegree.sqrt_logb_le_pdeg,
    `OrDegree.card_le_of_dependsOnAll,
    `OrDegree.logb_blockSensitivity_le,
    `OrDegree.exists_dependsOnAll_pdeg_le]
  let other := [
    `OrDegree.audit_positive,
    `OrDegree.audit_threshold,
    `OrDegree.audit_margin,
    `OrDegree.audit_lower,
    `OrDegree.audit_upper,
    `OrDegree.le_pdeg_OR,
    `OrDegree.logb_le_pdeg_OR,
    `OrDegree.pdeg_OR_le,
    `OrDegree.pdeg_OR_le_classical,
    `OrDegree.le_pr_scaleMixture,
    `OrDegree.le_pdeg_of_one_scale,
    `OrDegree.lt_pdeg_of_many_scales,
    `OrDegree.escapeProb_le]
  let checks := asymptotic ++ finite ++ other
  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root common | throwError "Incomplete traversal from {root}"
    if root == `OrDegree.audit_corollary || root == `OrDegree.least_degree_of_any_function then
      for n in finite do
        unless seen.contains n do throwError "Missing finite step {n} from {root}"
      for n in asymptotic do
        unless seen.contains n == (root == `OrDegree.least_degree_of_any_function) do
          throwError "Unexpected dependency result for {n} from {root}"
    logInfo m!"{root}"
    for n in checks do
      if n != root && seen.contains n then logInfo m!"  {n}"

#print axioms OrDegree.audit_corollary
#print axioms OrDegree.least_degree_of_any_function
#print axioms OrDegree.lower_bound
#print axioms OrDegree.upper_bound
#print axioms OrDegree.tight_at_every_error
#print axioms OrDegree.one_polynomial_at_many_scales
#print axioms OrDegree.audit_lower
#print axioms OrDegree.audit_upper
#print axioms OrDegree.audit_positive
#print axioms OrDegree.audit_threshold
#print axioms OrDegree.audit_margin
