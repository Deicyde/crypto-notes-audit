import Original

/- Based in part on the numerical and counting arguments in Anthropic PBC's
Note 147 (CC0 1.0), in particular Parameters.lean, Candidates.lean, Layers.lean
and Parity.lean. See Bridge.md for the precise scope of the new proofs. -/

namespace ParityThreshold

open Real Finset Complexity Function

variable {n k e j : ℕ} {C : Circuit (Fin n) Unit} {Λ : Layers C e}

/-- Start only with the public statement on Fin. Use a bijection of free coordinates
and a separate bijection of gates, so the same subcube has to work for all gates. -/
theorem audit_restrict (common : CommonSubcube) {γ : Type} [Fintype γ]
    (a : Fin n → Bool) (S : Finset (Fin n)) (m : 0 < Fintype.card γ)
    (large : logb 2 (32 * Fintype.card γ) ^ 2 ≤ k) (space : 10 ^ 5 * Fintype.card γ * k ≤ #S)
    {f : γ → (Fin n → Bool) → Bool} (hf : ∀ g, IsThreshold (f g)) :
    ∃ b T, #T = k ∧ subcube b T ⊆ subcube a S ∧ ∀ g, ∀ x ∈ subcube b T, f g x = f g b := by
  classical
  let p := Fintype.equivFin S
  let q := Fintype.equivFin γ
  let lift := fun y => updateFinset a S (y ∘ p)
  let gate := fun i y => f (q.symm i) (lift y)
  have valid (i) : IsThreshold (gate i) :=
    ((hf (q.symm i)).restrict a S).subst (s := 0) (fun t => .input (p t)) (fun _ => false)
  obtain ⟨y, U, card, fixed⟩ := common _ _ k m large (by simpa using space) gate valid
  let emb : Fin (Fintype.card S) ↪ Fin n := p.symm.toEmbedding.trans (Embedding.subtype _)
  refine ⟨lift y, U.map emb, (card_map _).trans card, ?_, ?_⟩
  · apply subcube_subset (updateFinset_mem_subcube _)
    intro i hi
    obtain ⟨t, _, rfl⟩ := mem_map.1 hi
    exact (p.symm t).2
  · intro g x hx
    let z := x ∘ emb
    have mem : z ∈ subcube y U := by
      intro i hi
      have eq := hx (emb i) (fun h => hi ((mem_map' _).1 h))
      simpa [z, lift, emb, updateFinset, Function.comp] using eq
    have retr : lift z = x := by
      funext i
      by_cases inside : i ∈ S
      · simp [lift, z, emb, updateFinset, inside]
      · have out : i ∉ U.map emb := by
          intro hi
          obtain ⟨t, _, rfl⟩ := mem_map.1 hi
          exact inside (p.symm t).2
        simpa [lift, updateFinset, inside] using (hx i out).symm
    simpa only [gate, q.symm_apply_apply, retr] using fixed (q g) z mem

/-- The dimension constraint only needs to be checked for layers that fit. -/
theorem audit_layers (common : CommonSubcube) (hC : C.Over .threshold)
    (pos : 0 < k)
    (large : ∀ i < j, 32 * Λ.width i ≤ n → logb 2 (32 * Λ.width i) ^ 2 ≤ k)
    (space : (∏ i ∈ range j, max 1 (10 ^ 5 * Λ.width i)) * k ≤ n) :
    ∃ a S, #S = k ∧ Λ.ConstantBelow j a S := by
  induction j generalizing k with
  | zero =>
    obtain ⟨S, _, card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simpa using space)
    exact ⟨fun _ => false, S, card, fun g hg => absurd hg (Nat.not_lt_zero _)⟩
  | succ j ih =>
    let r := max 1 (10 ^ 5 * Λ.width j)
    have bigger : k ≤ r * k := Nat.le_mul_of_pos_left k (by unfold r; omega)
    obtain ⟨a, S, card, lower⟩ := ih (pos.trans_le bigger)
      (fun i hi h => (large i (by omega) h).trans (Nat.cast_le.2 bigger))
      (by rwa [prod_range_succ, mul_assoc] at space)
    by_cases zero : Λ.width j = 0
    · refine ⟨a, S, by simpa [r, zero] using card, fun g hg => lower g ?_⟩
      have := filter_eq_empty_iff.1 (card_eq_zero.1 zero) (mem_univ g)
      omega
    have slots : #S = 10 ^ 5 * Λ.width j * k := by
      simpa only [r, max_eq_right (by omega : 1 ≤ 10 ^ 5 * Λ.width j)] using card
    have fit : 32 * Λ.width j ≤ n := by
      have := Nat.le_mul_of_pos_right (10 ^ 5 * Λ.width j) pos
      have := card_finset_fin_le S
      omega
    have count : Fintype.card {g // Λ.layer g = j} = Λ.width j := Fintype.card_subtype _
    choose f ht eq using fun g : {g // Λ.layer g = j} => lower.exists_threshold hC g.2.le
    obtain ⟨b, T, hT, sub, fixed⟩ := audit_restrict common a S (k := k)
      (by rw [count]; omega) (by rw [count]; exact large j (by omega) fit) (by rw [count, slots]) ht
    refine ⟨b, T, hT, fun g hg x hx => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hg with lt | same
    · exact (lower g lt x (sub hx)).trans (lower g lt b (sub self_mem_subcube)).symm
    · let t : {g // Λ.layer g = j} := ⟨g, same⟩
      exact (eq t x (sub hx)).symm.trans ((fixed t x hx).trans (eq t b (sub self_mem_subcube)))

/-- The logarithm can use the smaller of the input length and 32 times the size budget.
Only the square needs to be rounded. The budget need not reach the depth cap. -/
theorem audit_bound (common : CommonSubcube) {s : ℕ}
    (h : InSizeDepth .threshold (parity n) s (e + 1)) (ep : 0 < e)
    (budget : 3 * e ≤ 10 ^ 5 * s) (two : 2 ≤ k)
    (large : logb 2 (min n (32 * s) : ℕ) ^ 2 ≤ k) :
    e / (10 ^ 5 : ℝ) * (n / (k : ℝ)) ^ (1 / (e : ℝ)) < s := by
  obtain ⟨D, L, hC, size, computes⟩ := exists_layers h
  have kp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have pos : (0 : ℝ) < e := by exact_mod_cast ep
  have product : n < (∏ i ∈ range e, max 1 (10 ^ 5 * L.width i)) * k := by
    by_contra! space
    have width (i : ℕ) (_ : i < e) (fit : 32 * L.width i ≤ n) : logb 2 (32 * L.width i) ^ 2 ≤ k := by
      have le : L.width i ≤ s := (card_finset_fin_le _).trans size
      have cut := le_min fit (Nat.mul_le_mul_left 32 le)
      have sq := pow_le_pow_left₀ (logb_two_natCast_nonneg _) (logb_natCast_le_logb_natCast one_le_two cut) 2
      push_cast at sq large
      exact sq.trans large
    obtain ⟨a, S, card, fixed⟩ := audit_layers common hC (by omega : 0 < k) width space
    have := fixed.card_lt_two hC computes
    omega
  have gates : ∑ i ∈ range e, (L.width i : ℝ) ≤ s := by exact_mod_cast L.sum_width_le.trans size
  have big : 3 * (e : ℝ) ≤ 10 ^ 5 * s := by exact_mod_cast budget
  have power : (n : ℝ) / k < (10 ^ 5 * s / e : ℝ) ^ e := calc
    _ < ∏ i ∈ range e, max 1 (10 ^ 5 * L.width i : ℝ) := (div_lt_iff₀ kp).2 (by exact_mod_cast product)
    _ ≤ _ := prod_max_one_le (fun _ => by positivity) ((le_div_iff₀ pos).2 big)
      (by rw [← mul_sum, mul_div_cancel₀ _ pos.ne']; linarith)
  have root := rpow_lt_rpow (by positivity) power (inv_pos.2 pos)
  rw [pow_rpow_inv_natCast (by positivity) ep.ne', lt_div_iff₀ pos] at root
  rw [one_div]
  linarith

theorem audit_implication (common : CommonSubcube) : ParityLowerBound := by
  rintro n d hn hd C hC ⟨path, longest⟩ computes
  have gates := path.le C.depthAtMost_size
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have two : 1 < ⌈logb 2 n⌉₊ := Nat.lt_ceil.2 <|
    (lt_logb_iff_pow_lt one_lt_two (Nat.cast_pos.2 (by omega))).2 (by exact_mod_cast hn)
  rw [Nat.cast_succ, add_sub_cancel_right]
  have h := (inSizeDepth_of_paths hC longest).congr fun x => (computes x).symm
  have power : 2 ≤ ⌈logb 2 n⌉₊ ^ 2 := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_left two 2)
  have le := logb_natCast_le_logb_natCast one_le_two (min_le_left n (32 * C.size))
  have result := audit_bound common h (by omega) (by omega) power
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (logb_two_natCast_nonneg _) (le.trans (Nat.le_ceil _)) 2)
  simpa only [Nat.cast_pow] using result

theorem audit_parity : ParityLowerBound := audit_implication common_subcube

end ParityThreshold

namespace ParityThreshold

open Real Finset

/-- One set of candidate bits is safe at every anchor where all the small-share
tests hold. Different gates may realize their least margins at different anchors. -/
theorem audit_anchors {ι γ : Type} [Fintype ι] [Fintype γ]
    (P : Parameters) (G : γ → StrictGate ι) (hm : Fintype.card γ = P.m)
    (C : Finset ι) (half : (P.n : ℝ) / 2 ≤ #C)
    (exists_good : ∃ a, ∀ g, SmallShares P (G g) a C) :
    ∃ S ⊆ C, #S = P.k ∧ ∀ a, (∀ g, SmallShares P (G g) a C) →
      ∀ g, ∀ x ∈ subcube a S, (0 < (G g).ℓ x ↔ 0 < (G g).ℓ a) := by
  classical
  have γpos : Nonempty γ := Fintype.card_pos_iff.1 (hm ▸ P.m_pos)
  let good := {a // ∀ g, SmallShares P (G g) a C}
  have populated : Nonempty good := by
    obtain ⟨a, ha⟩ := exists_good
    exact ⟨⟨a, ha⟩⟩
  choose a minimal using fun g => Finite.exists_min (fun b : good => |(G g).ℓ b.val|)
  let y := fun g i => if i ∈ C then (G g).share (a g).val i else 1
  have nonneg (g i) : 0 ≤ y g i := by
    unfold y
    split_ifs
    · exact (G g).share_nonneg _ _
    · exact zero_le_one
  have same (g) (i : ι) (hi : i ∈ C) : y g i = (G g).share (a g).val i := if_pos hi
  have k_pos : (0 : ℝ) < P.k := by linarith [P.one_le_k]
  obtain ⟨S, card, small⟩ := exists_free_bits (k := P.k) (L := P.L) y C
    (hk := (Nat.cast_lt (α := ℝ)).1 (by linarith [P.k_le]))
    (hL := by linarith [P.five_le_L])
    (gates := by rw [hm, Parameters.L, two_rpow_logb] <;> linarith [P.one_le_m])
    (nonneg := nonneg)
    (each := fun g i hi => (same g i hi).trans_le ((a g).property g |>.each i hi))
    (total := fun g => by
      rw [sum_congr rfl (same g)]
      linarith [(le_div_iff₀ (by linarith)).1 ((a g).property g).total])
  have sub : S ⊆ C := by
    intro i hi
    by_contra out
    obtain ⟨g⟩ := γpos
    have eq : y g i = 1 := if_neg out
    have := single_le_sum (f := y g) (fun i _ => nonneg g i) hi
    exact (not_lt_of_ge (eq.ge.trans this)) (small g)
  refine ⟨S, sub, card, fun b hb g x hx => (G g).same_sign b (lt_of_le_of_lt ?_ (small g)) hx⟩
  apply sum_le_sum
  intro i hi
  rw [same g i (sub hi), StrictGate.share, StrictGate.share]
  exact div_le_div_of_nonneg_left (abs_nonneg _) ((G g).margin_pos _) (minimal g ⟨b, hb⟩)

section

variable {ι γ : Type} [Fintype ι] [Fintype γ] [DecidableEq ι]
variable {P : Parameters} {G : γ → StrictGate ι} {A : γ × Fin P.J → Finset ι}

/-- The actual simultaneous test on the unsold bits, including equality in the cutoff. -/
def AuditGood (P : Parameters) (G : γ → StrictGate ι) (A : γ × Fin P.J → Finset ι)
    (x : ι → Bool) : Prop :=
  ∀ p, A p = ∅ → #{i ∈ (sold A)ᶜ | 40 / (P.u p.2 : ℝ) ≤ (G p.1).share x i} < P.r p.2

/-- Retain the numerical bound just before the last step of Parameters.exceptions. -/
theorem audit_mass (hA : MostProfitable (offers P G) A) (hm : Fintype.card γ = P.m) :
    31 / 32 ≤ (inputLaw (offers P G) A).pr (AuditGood P G A) := by
  let μ := inputLaw (offers P G) A
  let bad := fun p x => A p = ∅ ∧ P.r p.2 ≤
    #{i ∈ (sold A)ᶜ | 40 / (P.u p.2 : ℝ) ≤ (G p.1).share x i}
  have union : μ.pr (fun x => ∃ p, bad p x) ≤ P.m * ∑ j ∈ range P.J, (2 / 5 : ℝ) ^ P.u j :=
    (μ.pr_exists_le bad).trans ((sum_le_sum fun p _ => hA.few_heavy_if_off p).trans_eq
      (sum_offers hm fun j => (2 / 5) ^ P.u j))
  have mass : P.m * ∑ j ∈ range P.J, (2 / 5 : ℝ) ^ P.u j ≤ 1 / 32 := by
    have m : (0 : ℝ) < P.m := Nat.cast_pos.2 P.m_pos
    have each (j) : (2 / 5 : ℝ) ^ P.u j ≤ ((32 * P.m : ℝ) ^ 2)⁻¹ :=
      calc (2 / 5 : ℝ) ^ P.u j ≤ 2⁻¹ ^ P.u j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ _ := by
          rw [inv_pow]
          refine inv_anti₀ (by positivity) ((logb_le_iff_le_pow one_lt_two (by positivity)).1 ?_)
          rw [logb_pow, ← Parameters.L, Nat.cast_ofNat]
          linarith [P.L_le_u j, P.five_le_L]
    have dials : (P.J : ℝ) ≤ 32 * P.m := P.J_le_L.trans (logb_two_le_self (by positivity))
    calc P.m * ∑ j ∈ range P.J, (2 / 5 : ℝ) ^ P.u j ≤ P.m * (32 * P.m * ((32 * P.m : ℝ) ^ 2)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => each j).trans ?_) m.le
          rw [sum_const, card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right dials (by positivity)
      _ = 1 / 32 := by field_simp
  have other : (μ.pr fun x => ¬ ∃ p, bad p x) ≤ μ.pr (AuditGood P G A) :=
    μ.pr_mono fun x none p off => not_le.1 fun many => none ⟨p, off, many⟩
  rw [μ.pr_not] at other
  exact le_trans (by linarith : (31 : ℝ) / 32 ≤ 1 - μ.pr (fun x => ∃ p, bad p x)) other

/-- A single pool of candidates and a single set of free coordinates cover every good
input for this maximizing allocation. The count follows the accounting in Candidates.lean. -/
theorem audit_uniform (hA : MostProfitable (offers P G) A)
    (hn : Fintype.card ι = P.n) (hm : Fintype.card γ = P.m) :
    ∃ C S, 13 * (P.n : ℝ) / 25 ≤ #(C : Finset ι) ∧ S ⊆ C ∧ #S = P.k ∧
      31 / 32 ≤ (inputLaw (offers P G) A).pr (AuditGood P G A) ∧
      ∀ a, AuditGood P G A a → (∀ g, SmallShares P (G g) a C) ∧
        ∀ g, ∀ x ∈ subcube a S, (0 < (G g).ℓ x ↔ 0 < (G g).ℓ a) := by
  classical
  have : Nonempty γ := Fintype.card_pos_iff.1 (hm ▸ P.m_pos)
  have : Nonempty (Fin P.J) := ⟨⟨0, P.J_pos⟩⟩
  have mass := audit_mass hA hm
  obtain ⟨b, hb⟩ := (inputLaw (offers P G) A).exists_of_pr_pos
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 31 / 32) mass)
  let good := {x // AuditGood P G A x}
  have : Nonempty good := ⟨⟨b, hb⟩⟩
  choose a least using fun g => Finite.exists_min (fun z : good => |(G g).ℓ z.val|)
  have remove (g) : ∃ T, #T ≤ P.r 0 + 2 * ∑ j, #(A (g, j)) ∧
      ∀ x, AuditGood P G A x → SmallShares P (G g) x ((sold A)ᶜ \ T) := by
    obtain ⟨j₀, le, off, size⟩ := hA.toIsAllocation.exists_declined g
    obtain ⟨T, _, hT, each, total⟩ := strike_out_largest ((G g).share (a g).val)
      (θ := fun j => 40 / P.u j) P.r_succ (fun j => by positivity) le (sold A)ᶜ
      (((card_le_univ _).trans hn.le).trans P.lt_r_J.le)
      fun j h hj => ((a g).property (g, ⟨j, hj⟩) (off _ h)).le
    refine ⟨T, hT.trans size, fun x hx => ?_⟩
    have dom (i) : (G g).share x i ≤ (G g).share (a g).val i :=
      div_le_div_of_nonneg_left (abs_nonneg _) ((G g).margin_pos _) (least g ⟨x, hx⟩)
    exact ⟨fun i hi => (dom i).trans ((each i hi).elim fun j h => h.trans (P.each_share j)),
      (sum_le_sum fun i _ => dom i).trans (total.trans P.total_share)⟩
  choose T hT small using remove
  let C := (sold A ∪ univ.biUnion T)ᶜ
  have many : 13 * (P.n : ℝ) / 25 ≤ #C := by
    unfold C
    have fewSold : (#(sold A) : ℝ) ≤ 6 * (P.m * ∑ j ∈ range P.J, (P.u j : ℝ)) :=
      hA.few_sold.trans_eq (by rw [Nat.cast_sum, ← sum_offers hm]; rfl)
    -- No bit is sold twice, so the purchases of the gates add up to the number sold.
    have purchases : #(sold A) = ∑ g, ∑ j, #(A (g, j)) :=
      (card_biUnion fun p _ q _ => hA.disjoint p q).trans (Fintype.sum_prod_type _)
    have struck : #(univ.biUnion T) ≤ P.m * P.r 0 + 2 * #(sold A) :=
      card_biUnion_le.trans ((sum_le_sum fun g _ => hT g).trans_eq <| by
        rw [sum_add_distrib, ← mul_sum, ← purchases, sum_const, card_univ, hm, smul_eq_mul])
    have count : P.n ≤ #(sold A ∪ univ.biUnion T)ᶜ + P.m * P.r 0 + 3 * #(sold A) := by
      have := card_union_le (sold A) (univ.biUnion T)
      rw [card_compl]
      omega
    rify at count
    linarith [P.total_degree, P.r_zero_le, P.m_le, P.n_pos]
  have all (x) (hx : AuditGood P G A x) (g) : SmallShares P (G g) x C :=
    (small g x hx).mono fun i => by simp +contextual [C]
  obtain ⟨S, sub, card, fixed⟩ := audit_anchors P G hm C (by linarith [P.n_pos]) ⟨b, all b hb⟩
  exact ⟨C, S, many, sub, card, mass, fun x hx => ⟨all x hx, fixed x (all x hx)⟩⟩

end

/-- Reassemble the public finite statement via the uniform anchor conclusion. -/
theorem audit_subcube : CommonSubcube := by
  intro n m k pos big room f threshold
  let P : Parameters := ⟨n, m, k, pos, big, room⟩
  choose G agrees using fun g => (threshold g).exists_strictGate
  obtain ⟨A, best⟩ := exists_mostProfitable (offers P G)
  obtain ⟨C, S, _, _, card, mass, uniform⟩ := audit_uniform best (Fintype.card_fin n) (Fintype.card_fin m)
  obtain ⟨a, good⟩ := (inputLaw (offers P G) A).exists_of_pr_pos
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 31 / 32) mass)
  exact ⟨a, S, card, fun g x hx => Bool.eq_iff_iff.2
    ((agrees g x).trans (((uniform a good).2 g x hx).trans (agrees g a).symm))⟩

theorem audit_combined : ParityLowerBound := audit_implication audit_subcube

end ParityThreshold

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
  let old := [
    `ParityThreshold.size_lower_bound,
    `ParityThreshold.Layers.product_of_widths,
    `ParityThreshold.Layers.exists_constantBelow,
    `ParityThreshold.Layers.ConstantBelow.succ,
    `ParityThreshold.exists_common_subcube_within]
  let pooled := [
    `ParityThreshold.exists_candidates,
    `ParityThreshold.MostProfitable.exists_struck,
    `ParityThreshold.MostProfitable.exists_input]
  let core := [
    `ParityThreshold.MostProfitable.few_heavy_if_off,
    `ParityThreshold.MostProfitable.switch,
    `ParityThreshold.MostProfitable.wide_if_off,
    `ParityThreshold.MostProfitable.narrow_if_on,
    `ParityThreshold.MostProfitable.few_sold,
    `ParityThreshold.dial_turns,
    `ParityThreshold.few_bits_turn,
    `ParityThreshold.Parameters.total_degree,
    `ParityThreshold.Parameters.total_share,
    `ParityThreshold.exists_free_bits,
    `ParityThreshold.StrictGate.same_sign,
    `ParityThreshold.IsThreshold.exists_strictGate,
    `subPoisson_subset_sum]
  let last := [
    `ParityThreshold.inSizeDepth_of_paths,
    `ParityThreshold.Layers.ConstantBelow.card_lt_two,
    `ParityThreshold.Layers.ConstantBelow.exists_threshold,
    `ParityThreshold.weights_are_arbitrary,
    `ParityThreshold.prod_max_one_le]
  let added := [
    `ParityThreshold.audit_bound,
    `ParityThreshold.audit_layers,
    `ParityThreshold.audit_restrict]
  let roots := [
    `ParityThreshold.parity_lower_bound,
    `ParityThreshold.audit_implication,
    `ParityThreshold.audit_parity,
    `ParityThreshold.audit_combined]
  let extra := [
    `ParityThreshold.common_subcube,
    `ParityThreshold.exists_common_subcube,
    `ParityThreshold.audit_anchors,
    `ParityThreshold.audit_mass,
    `ParityThreshold.audit_uniform,
    `ParityThreshold.audit_subcube]
  let checks := old ++ pooled ++ core ++ last ++ added ++ extra
  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root `ParityThreshold.parity_lower_bound
      | throwError "Incomplete traversal from {root}"
    logInfo m!"{root}"
    for n in checks do
      let expected :=
        if old.contains n then root == `ParityThreshold.parity_lower_bound
        else if pooled.contains n then root == `ParityThreshold.audit_parity || root == `ParityThreshold.parity_lower_bound
        else if core.contains n then root != `ParityThreshold.audit_implication
        else if last.contains n then true
        else if added.contains n then root != `ParityThreshold.parity_lower_bound
        else if n == `ParityThreshold.common_subcube then root == `ParityThreshold.audit_parity
        else if n == `ParityThreshold.exists_common_subcube then
          root == `ParityThreshold.audit_parity || root == `ParityThreshold.parity_lower_bound
        else root == `ParityThreshold.audit_combined
      unless seen.contains n == expected do throwError "Unexpected proof dependency status for {n} from {root}"
      if seen.contains n then logInfo m!"  {n}"

#print axioms ParityThreshold.weights_are_arbitrary
#print axioms ParityThreshold.common_subcube
#print axioms ParityThreshold.large_common_subcube
#print axioms ParityThreshold.every_exponent_above_one
#print axioms ParityThreshold.subcube_is_optimal
#print axioms ParityThreshold.counting_circuit
#print axioms ParityThreshold.most_inputs_need_fewer_gates
#print axioms ParityThreshold.parity_lower_bound
#print axioms ParityThreshold.counting_is_optimal
#print axioms ParityThreshold.audit_anchors
#print axioms ParityThreshold.audit_subcube
#print axioms ParityThreshold.audit_restrict
#print axioms ParityThreshold.audit_layers
#print axioms ParityThreshold.audit_bound
#print axioms ParityThreshold.audit_implication
#print axioms ParityThreshold.audit_parity
#print axioms ParityThreshold.audit_combined
#print axioms ParityThreshold.audit_mass
#print axioms ParityThreshold.audit_uniform
