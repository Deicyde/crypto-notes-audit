import Original

/-!
# Note 139, Lemma 20.2 with no input length restriction

Pull the measured bit backwards. At most one plus (k−1) times the gate count
many sites survive. Prepare only the surviving input bits. The rest of the
proof adapts Observable.lean and ToSignedSum.lean at the pinned revision.
-/
noncomputable section
namespace Superlinear.Quantum
open Complexity Shared.Quantum Matrix Function Finset

variable {α Ω : Type} [Bits α] {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {k s : ℕ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem audit_lift (S : Finset ι) (w : κ ↪ ι) (A : Op (κ → Bool)) (contained : ∀ i, w i ∈ S) :
    ∃ B, onWires w A = onWires (Embedding.subtype (· ∈ S)) B := by
  let u : κ ↪ S := ⟨fun i => ⟨w i, contained i⟩, fun _ _ h => w.injective (congrArg Subtype.val h)⟩
  exact ⟨onWires u A, (onWires_onWires (Embedding.subtype (· ∈ S)) u A).symm⟩

/-- The backwards light cone of an arbitrary single-site observable.
The support is a set of physical sites, possibly including advice. -/
theorem audit_cone (C : QCircuit (gatesOn k) ι) (o : ι) (Z : Op (Fin 1 → Bool)) :
    ∃ S : Finset ι, S.card ≤ (k - 1) * C.length + 1 ∧
      ∃ B, C.opᴴ * onWires (wire₁ o) Z * C.op = onWires (Embedding.subtype (· ∈ S)) B := by
  induction C with
  | nil =>
    refine ⟨{o}, by simp, ?_⟩
    simp only [QCircuit.op, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact audit_lift _ _ _ (by simp)
  | cons g C ih =>
    obtain ⟨S, small, B, rep⟩ := ih
    rw [List.length_cons, Nat.mul_succ]
    have first : (QCircuit.op (g :: C))ᴴ * onWires (wire₁ o) Z * (QCircuit.op (g :: C)) =
        g.opᴴ * (((QCircuit.op C)ᴴ * onWires (wire₁ o) Z * QCircuit.op C) * g.op) := by
      simp only [QCircuit.op, conjTranspose_mul, Matrix.mul_assoc]
    rw [first, rep]
    let W := univ.map g.wires
    by_cases apart : Disjoint S W
    · have comm : onWires (Embedding.subtype (· ∈ S)) B * g.op =
          g.op * onWires (Embedding.subtype (· ∈ S)) B := by
        refine onWires_comm _ _ g.wires g.gate.matrix fun i j eq => ?_
        apply disjoint_left.mp apart i.property
        change i.val = _ at eq
        rw [eq]
        simp [W]
      have unit : g.opᴴ * g.op = 1 := IsIsometry.onWires g.mem.2 g.wires
      exact ⟨S, by omega, B, by rw [comm, ← Matrix.mul_assoc, unit, Matrix.one_mul]⟩
    · obtain ⟨i, hi, hw⟩ := not_disjoint_iff.mp apart
      have overlap : 0 < (S ∩ W).card := card_pos.mpr ⟨i, mem_inter.mpr ⟨hi, hw⟩⟩
      have few : W.card ≤ k := by simpa [W] using g.mem.1
      have total := card_union_add_card_inter S W
      obtain ⟨D, d⟩ := audit_lift (S ∪ W) (Embedding.subtype (· ∈ S)) B
        (fun i => mem_union_left _ i.property)
      obtain ⟨E, e⟩ := audit_lift (S ∪ W) g.wires g.gate.matrix (fun i => mem_union_right _ (by simp [W]))
      refine ⟨S ∪ W, by omega, Eᴴ * D * E, ?_⟩
      rw [d, PlacedGate.op, e, conjTranspose_onWires, onWires_mul, onWires_mul, Matrix.mul_assoc]

theorem audit_slice (M : Op (ι ⊕ κ → Bool)) (a : ι → Bool) (ψ : Ket (κ → Bool)) :
    braket (inputState a ψ) (M *ᵥ inputState a ψ) =
      ∑ u, star (ψ u) * ∑ v, M (Sum.elim a u) (Sum.elim a v) * ψ v := by
  have split (x : ι → Bool) (v : κ → Bool) :
      inputState a ψ (Sum.elim x v) = if x = a then ψ v else 0 := by
    change ket a x * ψ v = _
    simp [ket_apply]
  rw [braket_def, Shared.Quantum.sum_sumElim, sum_eq_single a]
  · refine sum_congr rfl fun u _ => ?_
    rw [split, if_pos rfl]
    apply congrArg (star (ψ u) * ·)
    rw [Matrix.mulVec, dotProduct, Shared.Quantum.sum_sumElim, sum_eq_single a]
    · simp only [split, ite_true, eq_self]
    · intro x _ ne
      simp only [split, if_neg ne, mul_zero, sum_const_zero]
    · simp
  · intro x _ ne
    simp only [split, if_neg ne, star_zero, zero_mul, sum_const_zero]
  · simp

/- Even entangled advice gives the same scalar on two inputs that agree on S. -/
theorem audit_agree (S : Finset (ι ⊕ κ)) (B : Op (S → Bool)) (a b : ι → Bool) (ψ : Ket (κ → Bool))
    (same : ∀ i, Sum.inl i ∈ S → a i = b i) :
    let M := onWires (Embedding.subtype (· ∈ S)) B
    braket (inputState a ψ) (M *ᵥ inputState a ψ) =
    braket (inputState b ψ) (M *ᵥ inputState b ψ) := by
  intro M
  rw [audit_slice, audit_slice]
  have sub (u : κ → Bool) : Sum.elim a u ∘ Embedding.subtype (· ∈ S) =
      Sum.elim b u ∘ Embedding.subtype (· ∈ S) := by
    funext i
    rcases i with ⟨i | i, hi⟩
    · exact same i hi
    · rfl
  refine sum_congr rfl fun u _ => congrArg (star (ψ u) * ·) (sum_congr rfl fun v _ => ?_)
  have iff : (∀ i, i ∉ Set.range (Embedding.subtype (· ∈ S)) → Sum.elim a u i = Sum.elim a v i) ↔
      (∀ i, i ∉ Set.range (Embedding.subtype (· ∈ S)) → Sum.elim b u i = Sum.elim b v i) := by
    constructor <;> intro H i hi <;> cases i with
    | inl => rfl
    | inr j => exact H (.inr j) hi
  simp only [M, onWires, of_apply, iff, sub]
  split_ifs <;> rfl

/-- Prepare only inputs in the support of the pulled-back measurement. -/
theorem audit_observable (hk : 1 ≤ k) {f : α → Law F2} (h : HasQuantumCirc k f s) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (advice : Ket (ι → Bool)) (H : α → Op (ι → Bool)) (m : ℕ),
      IsState advice ∧ m ≤ 2 * (k * s) + 3 ∧ IsLocalProduct k H m ∧ (∀ x, (H x).IsHermitian) ∧
      ∀ x, (((f x).ex bitSign : ℝ) : ℂ) = braket advice (H x *ᵥ advice) := by
  classical
  obtain ⟨a, advice, C, output, isState, size, outcome⟩ := h
  let D : Op (Fin 1 → Bool) := diagonal fun v => (bitSign (v 0) : ℝ)
  obtain ⟨S, small, B, rep⟩ := audit_cone C (output ()) D
  let J : Finset (Idx α) := univ.filter fun i => Sum.inl i ∈ S
  have few : J.card ≤ S.card := by
    refine card_le_card_of_injOn (fun i => Sum.inl i) (fun i hi => (mem_filter.mp hi).2) ?_
    exact Sum.inl_injective.injOn
  obtain ⟨T, writing, writes⟩ := exists_writing (α := α) hk J
  let V (x : α) := C.op * onWires Embedding.inl (T x)
  let Z : Op (Idx α ⊕ Fin a → Bool) := diagonal fun z => (bitSign (z (output ())) : ℝ)
  have run : IsLocalProduct k V (J.card + C.length) := (isLocalProduct_circuit C).mul (writing.embed _)
  have read : IsLocal k fun _ : α => Z :=
    ⟨Fin 1, inferInstance, inferInstance, wire₁ (output ()), fun _ => 0, fun _ => diagonal fun v => (bitSign (v 0) : ℝ),
      hk, .const 0, fun _ => opNorm_le_one_of_isometry (isUnitary_diagonal fun v => by simp),
      fun _ => (onWires_diagonal (wire₁ (output ())) fun v => (bitSign (v 0) : ℝ)).symm⟩
  have hermitian : Z.IsHermitian := isHermitian_diagonal_iff.2 fun z => Complex.conj_ofReal _
  refine ⟨Idx α ⊕ Fin a, inferInstance, inferInstance, sideBySide zeros advice, fun x => (V x)ᴴ * Z * V x, _,
    (isState_ket _).sideBySide isState, ?_, (run.adjoint.mul read.product).mul run,
    fun x => isHermitian_conjTranspose_mul_mul _ hermitian, fun x => ?_⟩
  · have le := Nat.mul_le_mul_left (k - 1) size
    have arith : (k - 1) * s + s = k * s := by
      conv => rhs; lhs; rw [← Nat.sub_add_cancel hk]
      rw [Nat.add_mul, one_mul]
    omega
  let masked := fun i => decide (i ∈ J) && bitsOf x i
  have final : V x *ᵥ sideBySide zeros advice = C.op *ᵥ inputState masked advice := by
    rw [← mulVec_mulVec, onWires_inl_sideBySide, writes]
    rfl
  have same : braket (C.op *ᵥ inputState masked advice) (Z *ᵥ (C.op *ᵥ inputState masked advice)) =
      braket (C.op *ᵥ inputState (bitsOf x) advice) (Z *ᵥ (C.op *ᵥ inputState (bitsOf x) advice)) := by
    have readEq : Z = onWires (wire₁ (output ())) D :=
      (onWires_diagonal (wire₁ (output ())) fun v => (bitSign (v 0) : ℝ)).symm
    simp only [braket_mulVec_left, mulVec_mulVec, ← Matrix.mul_assoc, readEq, rep]
    exact audit_agree S B masked (bitsOf x) advice (by intro i hi; simp [masked, J, hi])
  have bias : (f x).ex bitSign = born (C.op *ᵥ inputState (bitsOf x) advice) fun z => bitSign (z (output ())) :=
    measures_iff.2 (outcome x) fun b => bitSign (b ())
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← braket_mulVec_left, final, same, bias, born, braket_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mulVec_diagonal, mul_left_comm, Complex.star_def, Complex.conj_mul']
  push_cast
  ring

/-- Only the qubits that are used matter. Every correlation of the bias is at most the norm of an operator on these. -/
theorem audit_small (hk : 1 ≤ k) {f : α → Law F2} (h : HasQuantumCirc k f s) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (H : α → Op (ι → Bool)) (m : ℕ),
      m ≤ 2 * (k * s) + 3 ∧ Fintype.card ι ≤ k * m ∧ IsLocalProduct k H m ∧ (∀ x, (H x).IsHermitian) ∧
      ∀ (Ω : Type) [Fintype Ω] (X : Ω → α) (φ : Ω → ℝ),
        |∑ ω, φ ω * (f (X ω)).ex bitSign| ≤ (∑ ω, (φ ω : ℂ) • H (X ω)).opNorm := by
  obtain ⟨ι, _, _, advice, H, m, isState, few, product, hermitian, bias⟩ := audit_observable hk h
  obtain ⟨used, small, restrict⟩ := product.exists_used
  obtain ⟨H', product', same⟩ := restrict used fun _ hi => hi
  refine ⟨used, inferInstance, inferInstance, H', m, few, by rwa [Fintype.card_coe], product',
    fun x => ?_, fun Ω _ X φ => ?_⟩
  · refine onWires_injective (Embedding.subtype (· ∈ used)) ?_
    rw [← conjTranspose_onWires, ← same]
    exact hermitian x
  · have expectation : ((∑ ω, φ ω * (f (X ω)).ex bitSign : ℝ) : ℂ) =
        braket advice (onWires (Embedding.subtype (· ∈ used)) (∑ ω, (φ ω : ℂ) • H' (X ω)) *ᵥ advice) := by
      simp only [onWires_sum, onWires_smul, ← same, sum_mulVec, smul_mulVec, braket_sum_right, braket_smul_right,
        ← bias, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, expectation]
    refine (norm_star_dotProduct_mulVec_le advice _ advice).trans ?_
    rw [isState.norm₂_eq, mul_one, mul_one]
    exact opNorm_onWires_le _ _

/-- Lemma 20.2 for arbitrary input length and width k unitary gates. -/
theorem audit_signed [Fintype Ω] (hk : 1 ≤ k) {f : α → Law F2} (circuit : HasQuantumCirc k f s) (hs : 1 ≤ s)
    (X : Ω → α) (φ : Ω → ℝ) (j : ℕ) :
    ∃ P : (Fin (2 ^ (j + 1)) → α) → ℝ, IsSignedSum P (simulationConstant k * (k * s) * 2 ^ (j + 1) * (j + 1)) ∧
      (∀ x, |P x| ≤ 1) ∧
      (∑ ω, φ ω * (f (X ω)).ex bitSign) ^ 2 ^ (j + 1) ≤
        2 ^ (simulationConstant k * (k * s)) * ∑ ω : Fin (2 ^ (j + 1)) → Ω, (∏ i, φ (ω i)) * P fun i => X (ω i) := by
  -- Step 1: the correlation is at most the norm of a weighted sum of observables.
  obtain ⟨ι, _, _, H, m, few, qubits, product, hermitian, le_norm⟩ := audit_small hk circuit
  have enough : 1 ≤ k * s := Nat.mul_pos hk hs
  have hm : m ≤ 5 * (k * s) := by omega
  -- Step 2: a diagonal entry of the `q`-th power of that sum is large.
  obtain ⟨y, large⟩ := exists_large_diagonal (H := ∑ ω, (φ ω : ℂ) • H (X ω)) (by
    simp only [IsHermitian, conjTranspose_sum, conjTranspose_smul, (hermitian _).eq, Complex.star_def,
      Complex.conj_ofReal]) j
  simp only [sum_smul_pow, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum, ← Complex.ofReal_prod,
    Complex.re_ofReal_mul] at large
  have shrinking := quarter_le_shrinking j
  have hq : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  generalize (2 ^ (j + 1) : ℕ) = q at *
  -- Steps 3 and 4: round the product of the `q` observables, and sum over its paths.
  have copies : IsLocalProduct k (fun x : Fin q → α => (List.ofFn fun i => H (x i)).prod) (q * m) :=
    .prod_ofFn fun i => product.comp_proj (IsProj.apply i)
  obtain ⟨P, signed, bounded, better⟩ :=
    copies.exists_signedSum (j + 1) y (fun (ω : Fin q → Ω) i => X (ω i)) fun ω => ∏ i, φ (ω i)
  refine ⟨P, signed.mono (simulation_size enough hq hm qubits), bounded, ?_⟩
  -- The losses are the dimension, and a factor 4 for each local operator of one observable.
  generalize ∑ ω : Fin q → Ω, (∏ i, φ (ω i)) * ((List.ofFn fun i => H (X (ω i))).prod y y).re = entry at large better
  generalize (∑ ω : Fin q → Ω, (∏ i, φ (ω i)) * P fun i => X (ω i)) = result at better ⊢
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at large
  have entry_nonneg : 0 ≤ entry :=
    nonneg_of_mul_nonneg_right ((pow_nonneg (opNorm_nonneg _) q).trans large) (by positivity)
  have rounding : (1 / 4) ^ m * entry ≤ result := by
    rw [pow_mul] at better
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) shrinking m) entry_nonneg).trans better
  have loss : Fintype.card ι + 2 * m ≤ simulationConstant k * (k * s) :=
    calc _ ≤ (k + 2) * m := by rw [Nat.add_mul]; omega
      _ ≤ (4 ^ (k + 1) * (8 * k + 20) + k + 7) * (5 * (k * s)) := Nat.mul_le_mul (by omega) hm
      _ = _ := by rw [simulationConstant]; ring
  calc _ ≤ |∑ ω, φ ω * (f (X ω)).ex bitSign| ^ q := (le_abs_self _).trans_eq (abs_pow _ _)
    _ ≤ 2 ^ Fintype.card ι * entry := (pow_le_pow_left₀ (abs_nonneg _) (le_norm Ω X φ) q).trans large
    _ = 2 ^ (Fintype.card ι + 2 * m) * ((1 / 4) ^ m * entry) := by
        rw [pow_add, pow_mul, mul_assoc, ← mul_assoc _ _ entry, ← mul_pow]
        norm_num
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ one_le_two loss) rounding (by positivity) (by positivity)

/-- The same, with means in place of sums. -/
theorem audit_mean [Finite Ω] [Nonempty Ω] (hk : 1 ≤ k) {f : α → Law F2} (circuit : HasQuantumCirc k f s)
    (hs : 1 ≤ s) (X : Ω → α) (φ : Ω → ℝ) (j : ℕ) :
    ∃ P : (Fin (2 ^ (j + 1)) → α) → ℝ, IsSignedSum P (simulationConstant k * (k * s) * 2 ^ (j + 1) * (j + 1)) ∧
      (∀ x, |P x| ≤ 1) ∧
      ((unif Ω).ex fun ω => φ ω * (f (X ω)).ex bitSign) ^ 2 ^ (j + 1) ≤
        2 ^ (simulationConstant k * (k * s)) *
          (unif (Fin (2 ^ (j + 1)) → Ω)).ex fun ω => (∏ i, φ (ω i)) * P fun i => X (ω i) := by
  have := Fintype.ofFinite Ω
  obtain ⟨P, signed, bounded, correlation⟩ := audit_signed hk circuit hs X φ j
  refine ⟨P, signed, bounded, ?_⟩
  rw [ex_unif, ex_unif, div_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right correlation (by positivity)

end Superlinear.Quantum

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
    `Superlinear.Quantum.exists_signedSum,
    `Superlinear.Quantum.exists_signedSum_mean,
    `Superlinear.Quantum.audit_signed,
    `Superlinear.Quantum.audit_mean]
  let common := [
    `Superlinear.Quantum.isLocalProduct_circuit,
    `Superlinear.Quantum.exists_writing,
    `Superlinear.Quantum.IsLocalProduct.exists_used,
    `Superlinear.Quantum.onWires_injective,
    `Superlinear.Quantum.opNorm_onWires_le,
    `Superlinear.Quantum.exists_large_diagonal,
    `Superlinear.Quantum.sum_smul_pow,
    `Superlinear.Quantum.IsLocalProduct.prod_ofFn,
    `Superlinear.Quantum.IsLocalProduct.comp_proj,
    `Superlinear.Quantum.IsLocalProduct.mem_convexHull,
    `Superlinear.Quantum.IsLocal.mem_convexHull,
    `Superlinear.Quantum.mem_convexHull_dyadic,
    `Superlinear.Quantum.opNorm_le_one_of_near,
    `Superlinear.Quantum.IsLocalProduct.exists_signedSum,
    `Superlinear.Quantum.HasPaths.isSignedSum,
    `Superlinear.Quantum.HasPaths.mul,
    `Superlinear.Quantum.hasPaths_onWires,
    `Superlinear.Quantum.IsDyadic.exists_phases,
    `Superlinear.Quantum.quarter_le_shrinking,
    `Superlinear.Quantum.simulation_size]
  let old := [
    `Superlinear.Quantum.exists_observable,
    `Superlinear.Quantum.exists_small_observable]
  let new := [
    `Superlinear.Quantum.audit_lift,
    `Superlinear.Quantum.audit_cone,
    `Superlinear.Quantum.audit_slice,
    `Superlinear.Quantum.audit_agree,
    `Superlinear.Quantum.audit_observable,
    `Superlinear.Quantum.audit_small]
  let former := [
    `Superlinear.Quantum.exists_signedSum]
  let latter := [
    `Superlinear.Quantum.audit_signed]
  let checks := common ++ old ++ new ++ former ++ latter
  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root `Superlinear.Quantum.exists_signedSum
      | throwError "Incomplete traversal from {root}"
    logInfo m!"{root}"
    for n in checks do
      let expected :=
        if common.contains n then true
        else if old.contains n || former.contains n then root == `Superlinear.Quantum.exists_signedSum || root == `Superlinear.Quantum.exists_signedSum_mean
        else root == `Superlinear.Quantum.audit_signed || root == `Superlinear.Quantum.audit_mean
      unless seen.contains n == expected do throwError "Unexpected dependency {n} from {root}"
      if seen.contains n then logInfo m!"  {n}"

#print axioms Superlinear.Quantum.exists_signedSum
#print axioms Superlinear.Quantum.exists_signedSum_mean
#print axioms Superlinear.Quantum.audit_signed
#print axioms Superlinear.Quantum.audit_mean
#print axioms Superlinear.Quantum.exists_observable
#print axioms Superlinear.Quantum.exists_small_observable
#print axioms Superlinear.Quantum.audit_lift
#print axioms Superlinear.Quantum.audit_cone
#print axioms Superlinear.Quantum.audit_slice
#print axioms Superlinear.Quantum.audit_agree
#print axioms Superlinear.Quantum.audit_observable
#print axioms Superlinear.Quantum.audit_small
#print axioms Superlinear.Quantum.isLocalProduct_circuit
#print axioms Superlinear.Quantum.exists_writing
#print axioms Superlinear.Quantum.IsLocalProduct.exists_used
#print axioms Superlinear.Quantum.onWires_injective
#print axioms Superlinear.Quantum.opNorm_onWires_le
#print axioms Superlinear.Quantum.exists_large_diagonal
#print axioms Superlinear.Quantum.sum_smul_pow
#print axioms Superlinear.Quantum.IsLocalProduct.prod_ofFn
#print axioms Superlinear.Quantum.IsLocalProduct.comp_proj
#print axioms Superlinear.Quantum.IsLocalProduct.mem_convexHull
#print axioms Superlinear.Quantum.IsLocal.mem_convexHull
#print axioms Superlinear.Quantum.mem_convexHull_dyadic
#print axioms Superlinear.Quantum.opNorm_le_one_of_near
#print axioms Superlinear.Quantum.IsLocalProduct.exists_signedSum
#print axioms Superlinear.Quantum.HasPaths.isSignedSum
#print axioms Superlinear.Quantum.HasPaths.mul
#print axioms Superlinear.Quantum.hasPaths_onWires
#print axioms Superlinear.Quantum.IsDyadic.exists_phases
#print axioms Superlinear.Quantum.quarter_le_shrinking
#print axioms Superlinear.Quantum.simulation_size
