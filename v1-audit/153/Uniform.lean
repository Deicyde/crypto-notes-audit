import Original

/- An alternative proof of the uniform transfer in Note 153, Corollary 5.1.
The matching reduction and the upper bound are from the original note. -/
namespace MonotoneMatching
open Finset

variable {n k : ℕ} {C : MonotoneCircuit (Sym2 (Fin n))}

/-- Every genuine edge, not only a promised subset, must be read. -/
theorem audit_input (hC : C.DecidesClique k) (hk : 2 ≤ k) (kn : k ≤ n)
    {a b : Fin n} (ne : a ≠ b) : ∃ g, C.gate g = .input s(a, b) := by
  obtain ⟨U, ab, -, card⟩ := exists_subsuperset_card_eq (subset_univ ({a, b} : Finset (Fin n)))
    ((card_pair ne).le.trans hk) (by simpa using kn)
  let G : SimpleGraph (Fin n) := { Adj := fun u w => u ≠ w ∧ u ∈ U ∧ w ∈ U }
  let D : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ s(x, y) ≠ s(a, b)
      symm.symm := fun x y h => ⟨G.symm.symm x y h.1, fun eq => h.2 (Sym2.eq_swap.trans eq)⟩
      loopless.irrefl := fun x h => G.irrefl h.1 }
  have yes : C.Accepts G.edgeSet :=
    (hC _).2 ⟨U, fun x hx y hy h => ⟨h, hx, hy⟩, card⟩
  by_contra! absent
  have keep {g} (h : C.Fires G.edgeSet g) : C.Fires D.edgeSet g := by
    induction h with
    | @input g i hg hi =>
      obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective i
      exact .input hg (D.mem_edgeSet.2 ⟨G.mem_edgeSet.1 hi, fun e => absent g (e ▸ hg)⟩)
    | and h _ ih => exact .and h ih
    | or h mem _ ih => exact .or h mem ih
  obtain ⟨T, clique, size⟩ := (hC D).1 (keep yes)
  have sub : T ⊆ U := by
    intro x hx
    obtain ⟨y, hy, different⟩ := exists_mem_ne (s := T) (by omega) x
    exact (clique hx hy different.symm).1.2.1
  have eq := eq_of_subset_of_card_le sub (by omega)
  subst T
  exact (clique (ab (by simp : a ∈ ({a, b} : Finset (Fin n)))) (ab (by simp)) ne).2 rfl

/-- Counting only the star at vertex zero already pays for the additive cost. -/
theorem audit_star (hC : C.DecidesClique k) (hk : 2 ≤ k) (kn : k ≤ n) : n ≤ C.size + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    choose g read using fun i : Fin m => audit_input hC hk kn (Fin.succ_ne_zero i).symm
    have unique : Function.Injective g := by
      intro i j same
      have eq := MonotoneMatching.Gate.input.inj ((read i).symm.trans (same ▸ read j))
      rcases Sym2.eq_iff.1 eq with h | h
      · exact Fin.succ_injective m h.2
      · exact (Fin.succ_ne_zero i h.2).elim
    simpa using Nat.succ_le_succ (Fintype.card_le_of_injective g unique)

theorem audit_capacity (t : ℕ) : 3 * t ≤ 3 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | _
    · decide
    · rw [pow_succ]
      omega

/-- The only case with no space to round up half the parts is n = 2k. -/
theorem audit_tight (hk : 2 ≤ k) : (2 : ℝ) ^ k ≤ 9 ^ (k / 2) := by
  have m := show 1 ≤ k / 2 by omega
  have h : (2 : ℝ) ^ (2 * (k / 2) + 1) ≤ 9 ^ (k / 2) := by
    generalize k / 2 = a at *
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le m
    rw [mul_add, show 2 * 1 + 2 * b + 1 = 3 + 2 * b by omega, pow_add, pow_mul, pow_add]
    gcongr <;> norm_num
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k ≤ 2 * (k / 2) + 1 by omega)).trans h

/-- Take the ceiling in the dense case whenever it fits. -/
theorem audit_parts (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    ∃ m t j, m + j = k ∧ m * 3 ^ t + j ≤ n ∧ (n / k : ℝ) ^ k ≤ 9 ^ (m * t) := by
  have pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨t, below, above⟩ := exists_nat_pow_near (x := (n / k : ℝ)) (y := 3)
    ((one_le_div pos).2 (by exact_mod_cast (by omega : k ≤ n))) (by norm_num)
  rcases Nat.eq_zero_or_pos t with rfl | large
  · by_cases full : n = 2 * k
    · refine ⟨k / 2, 1, k - k / 2, by omega, by omega, ?_⟩
      rw [mul_one, full, Nat.cast_mul, Nat.cast_two, mul_div_cancel_right₀ _ pos.ne']
      exact audit_tight hk
    · refine ⟨(k + 1) / 2, 1, k - (k + 1) / 2, by omega, by omega, ?_⟩
      norm_num at above
      rw [mul_one, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
      exact (pow_le_pow_left₀ (by positivity) above.le k).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · have room : k * 3 ^ t ≤ n := by exact_mod_cast (le_div_iff₀' pos).1 below
    refine ⟨k, t, 0, rfl, room, ?_⟩
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
    refine (pow_le_pow_left₀ (by positivity) above.le k).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-- No padding or requirement that each part has exactly t left vertices.
The count adapts Note 153's exists_circuit_subcubic to an arbitrary host. -/
theorem audit_pack {V : Type} [Fintype V] {m t j : ℕ} (decides : C.DecidesClique (m + j)) (two : 2 ≤ m + j)
    (room : m * 3 ^ t + j ≤ n) (fits : Fintype.card V ≤ m * t)
    {Γ : BipartiteGraph V} (degree : DegreeAtMost Γ 3) :
    ∃ D : MonotoneCircuit (V × V), D.DecidesWithin Γ HasPerfectMatching ∧ D.size ≤ 3 * (m * t) + C.size := by
  classical
  obtain ⟨e⟩ : Nonempty (V ↪ Fin m × Fin t) :=
    Function.Embedding.nonempty_of_card_le (by simpa using fits)
  let part (u : V) : Fin m ⊕ Fin j := .inl (e u).1
  have full (i) : Nat.card {u // part u = .inl i} ≤ t :=
    (Nat.card_le_card_of_injective (fun u => (e u.1).2) fun u u' eq =>
      Subtype.ext (e.injective (Prod.ext (Sum.inl.inj (u.2.trans u'.2.symm)) eq))).trans (by simp)
  have few : Nat.card (Piece Γ part) ≤ n := calc
    _ ≤ ∑ i, 3 ^ Nat.card {u // part u = i} := Piece.card_le degree
    _ ≤ ∑ _i : Fin m, 3 ^ t + ∑ _i : Fin j, 1 := by
      rw [Fintype.sum_sum_type]
      exact add_le_add (sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num) (full i)) (by simp [part])
    _ ≤ n := by simpa using room
  have := Fintype.ofFinite (Piece Γ part)
  obtain ⟨vertex⟩ : Nonempty (Piece Γ part ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card])
  have parts : Fintype.card (Fin m ⊕ Fin j) = m + j := by simp
  have : Nontrivial (Fin m ⊕ Fin j) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨D, matching, size⟩ := MonotoneCircuit.DecidesClique.exists_circuit_matching (parts.symm ▸ decides) vertex
  have count : Γ.ncard ≤ 3 * (m * t) := calc
    Γ.ncard = Nat.card (Σ u, {w | (u, w) ∈ Γ}) := Nat.card_congr (Equiv.setProdEquivSigma Γ)
    _ = ∑ u, {w | (u, w) ∈ Γ}.ncard := Nat.card_sigma
    _ ≤ ∑ _u : V, 3 := Finset.sum_le_sum fun u _ => (degreeAtMost_iff.1 degree).1 u
    _ = 3 * Fintype.card V := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ fits
  exact ⟨D, matching, size.trans_le (Nat.add_le_add_right count _)⟩

/-- A hard host may use strictly fewer than l vertices on each side. -/
def AuditHosts (a : ℝ) (L : ℕ) : Prop :=
  ∀ l : ℕ, L ≤ l → ∃ (V : Type) (_ : Fintype V) (Γ : BipartiteGraph V),
    Fintype.card V ≤ l ∧ DegreeAtMost Γ 3 ∧
      ∀ D : MonotoneCircuit (V × V), D.Separates Γ → (2 : ℝ) ^ (a * l) ≤ D.size

/-- Price the additional gates directly, without any asymptotic absorption. -/
theorem audit_charge {a : ℝ} {L l s : ℕ} (three : 3 ≤ s) (cost : 3 * l ≤ s + 1)
    (large : L ≤ l → (2 : ℝ) ^ (a * l) ≤ 3 * l + s) :
    (2 : ℝ) ^ (min (a / 2) (1 / (L + 1 : ℝ)) * l) ≤ s := by
  rcases le_or_gt L l with enough | few
  · have budget : (3 : ℝ) * l + s ≤ (s : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith : 3 * l + s ≤ s ^ 2)
    have ub := (large enough).trans budget
    refine le_of_pow_le_pow_left₀ (n := 2) (by positivity) (by positivity) ?_
    rw [← Real.rpow_mul_natCast zero_le_two]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) ub
    push_cast
    linarith [mul_le_mul_of_nonneg_right (min_le_left (a / 2) (1 / (L + 1 : ℝ))) l.cast_nonneg]
  · have cap : (l : ℝ) ≤ L + 1 := by exact_mod_cast (by omega : l ≤ L + 1)
    have small : 1 / (L + 1 : ℝ) * l ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    calc _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two
            ((mul_le_mul_of_nonneg_right (min_le_right _ _) l.cast_nonneg).trans small)
         _ ≤ _ := by rw [Real.rpow_one]; exact_mod_cast (by omega : 2 ≤ s)

/-- The same exponent works for all n and k, including the small matching sizes. -/
theorem audit_transfer {a : ℝ} {L : ℕ} (ha : 0 < a) (hosts : AuditHosts a L) :
    ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n → ∀ C : MonotoneCircuit (Sym2 (Fin n)),
      C.DecidesClique k → (n / k : ℝ) ^ (min (a / 2) (1 / (L + 1 : ℝ)) / 4 * k) ≤ C.size := by
  intro n k hk hn C hC
  have star := audit_star hC hk (by omega)
  obtain ⟨m, t, j, parts, room, ratio⟩ := audit_parts hk hn
  have cost : 3 * (m * t) ≤ C.size + 1 := by
    have := Nat.mul_le_mul_left m (audit_capacity t)
    rw [mul_left_comm m 3 t] at this
    omega
  have cap := audit_charge (a := a) (L := L) (by omega : 3 ≤ C.size) cost fun big => by
    obtain ⟨V, inst, Γ, fits, degree, hard⟩ := hosts _ big
    obtain ⟨D, correct, size⟩ := audit_pack (parts ▸ hC) (by omega) room fits degree
    exact (hard D correct.separates).trans (by exact_mod_cast size)
  let d := min (a / 2) (1 / (L + 1 : ℝ))
  have hd : 0 < d := by unfold d; positivity
  have pos : (0 : ℝ) ≤ n / k := by positivity
  have power : (n / k : ℝ) ^ k ≤ (2 : ℝ) ^ (4 * (m * t)) :=
    ratio.trans (by rw [pow_mul (2 : ℝ) 4 (m * t)]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  change (n / k : ℝ) ^ (d / 4 * k) ≤ _
  rw [mul_comm, Real.rpow_natCast_mul pos]
  refine (Real.rpow_le_rpow (by positivity) power (by positivity : 0 ≤ d / 4)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  convert cap using 2
  unfold d
  push_cast
  ring

theorem audit_clique {a : ℝ} {L : ℕ} (ha : 0 < a) (hosts : AuditHosts a L) : CliqueComplexity := by
  refine ⟨_, 5, ?_, fun n k hk hn => ⟨audit_transfer ha hosts n k hk hn, ?_⟩⟩
  · positivity
  · simpa only [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat] using clique_upper_bound hk hn

/-- Full matching needs only a copy of the small graph and diagonal edges outside. -/
theorem audit_full {a : ℝ} {L : ℕ} (ha : 0 < a) (hosts : AuditHosts a L) : MatchingLowerBound := by
  refine ⟨a, ha, L, fun n hn C solves => ?_⟩
  obtain ⟨V, inst, Γ, fits, _, bound⟩ := hosts n hn
  obtain ⟨f⟩ : Nonempty (V ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using fits)
  by_contra! small
  have hard : HardToSeparate Γ C.size := fun D hD => Nat.cast_lt.1 (small.trans_le (bound D hD))
  have huge : HardToSeparate (Set.univ : BipartiteGraph (Fin n)) C.size :=
    hard.embed f (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
  have ok : C.DecidesWithin Set.univ HasPerfectMatching := fun X _ => solves X
  exact (lt_irrefl _ (huge C ok.separates))

/-- Use the split graph on the torus itself. The cardinality need only be at most l.
The size comparison adapts Blueprint.needsExponentialSize from Note 153. -/
theorem audit_unpadded (B : Blueprint) {m₀ : ℕ}
    (hard : ∀ q [NeZero q], m₀ ≤ q ^ 2 → HardToSeparate (unionOfPerms (B.perms q)) (2 ^ (2 * q ^ 2))) :
    AuditHosts (2 * B.kinds : ℝ)⁻¹ (B.kinds + 4 * B.kinds * m₀) := by
  have pos : (0 : ℝ) < 2 * B.kinds := by have := B.kinds_pos; positivity
  intro l hl
  obtain ⟨fits, linear⟩ := B.side_spec (n := l) (by omega)
  have large : m₀ ≤ B.side l ^ 2 :=
    Nat.le_of_mul_le_mul_left (c := 4 * B.kinds) (by omega) (by have := B.kinds_pos; omega)
  refine ⟨_, inferInstance, split (B.perms (B.side l)) Set.univ, ?_, degreeAtMost_split _ _, ?_⟩
  · refine le_trans (le_of_eq ?_) fits
    simp only [Blueprint.kinds, Fintype.card_prod, ZMod.card]
    ring
  intro D separates
  have size := (hard _ large).split D separates
  calc (2 : ℝ) ^ ((2 * B.kinds : ℝ)⁻¹ * l) ≤ 2 ^ ((2 * B.side l ^ 2 : ℕ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ((inv_mul_le_iff₀ pos).2 ?_)
        exact_mod_cast linear.trans_eq (by ring)
    _ ≤ D.size := by rw [Real.rpow_natCast]; exact_mod_cast size.le

/-- Reuse the expander and the lower bound for the graph before it is split. -/
theorem audit_hosts : ∃ a > (0 : ℝ), ∃ L, AuditHosts a L := by
  obtain ⟨t, pos, m₀, hard⟩ := blowUp_hard (Fin 8 → Generator)
  have : NeZero t := ⟨pos.ne'⟩
  obtain ⟨B, contains⟩ := exists_blueprint (fun word : Fin 8 → Generator => List.ofFn word) (Fin t)
  refine ⟨_, ?_, _, audit_unpadded B (m₀ := m₀) ?_⟩
  · have := B.kinds_pos
    positivity
  intro q _
  rw [show q ^ 2 = Fintype.card (Torus q) by simp [sq]]
  exact fun large => contains q _ (hard (Torus q) _ (expands_walk q) large)

theorem audit_matching : MatchingLowerBound := by
  obtain ⟨_, pos, _, hosts⟩ := audit_hosts
  exact audit_full pos hosts

theorem audit_corollary : CliqueComplexity := by
  obtain ⟨_, pos, _, hosts⟩ := audit_hosts
  exact audit_clique pos hosts

end MonotoneMatching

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
    `MonotoneMatching.matching_lower_bound,
    `MonotoneMatching.clique_complexity,
    `MonotoneMatching.audit_matching,
    `MonotoneMatching.audit_corollary]
  let common := [
    `MonotoneMatching.blowUp_hard,
    `MonotoneMatching.expands_walk,
    `MonotoneMatching.exists_blueprint,
    `MonotoneMatching.Blueprint.side_spec,
    `MonotoneMatching.HardToSeparate.split,
    `MonotoneMatching.degreeAtMost_split,
    `MonotoneMatching.HasPerfectMatching.split,
    `MonotoneMatching.HasSurplus.split,
    `MonotoneMatching.HardToSeparate.embed,
    `MonotoneMatching.MonotoneCircuit.DecidesWithin.separates]
  let original := [
    `MonotoneMatching.HardToSeparate.numbered,
    `MonotoneMatching.Blueprint.vertex_injective,
    `MonotoneMatching.Blueprint.degreeAtMost_graph,
    `MonotoneMatching.Blueprint.hardToSeparate_graph,
    `MonotoneMatching.Blueprint.needsExponentialSize,
    `MonotoneMatching.Blueprint.logAdjacency_graph,
    `MonotoneMatching.exists_hard_graph,
    `MonotoneMatching.separation_lower_bound,
    `MonotoneMatching.degree_three_lower_bound]
  let bothCliques := [
    `MonotoneMatching.Piece.card_le,
    `MonotoneMatching.hasPerfectMatching_iff_pieces,
    `MonotoneMatching.MonotoneCircuit.exists_substitute_ands,
    `MonotoneMatching.MonotoneCircuit.DecidesClique.exists_circuit_matching,
    `MonotoneMatching.exists_circuit_dnf,
    `MonotoneMatching.exists_circuit_clique,
    `MonotoneMatching.clique_upper_bound]
  let originalClique := [
    `MonotoneMatching.MonotoneCircuit.DecidesClique.two_le_size,
    `MonotoneMatching.MonotoneCircuit.DecidesClique.exists_circuit_subcubic,
    `MonotoneMatching.exists_parts,
    `MonotoneMatching.exists_le_mul_log,
    `MonotoneMatching.clique_lower_bound]
  let newHosts := [
    `MonotoneMatching.audit_hosts,
    `MonotoneMatching.audit_unpadded]
  let newClique := [
    `MonotoneMatching.audit_input,
    `MonotoneMatching.audit_star,
    `MonotoneMatching.audit_capacity,
    `MonotoneMatching.audit_tight,
    `MonotoneMatching.audit_parts,
    `MonotoneMatching.audit_pack,
    `MonotoneMatching.audit_charge,
    `MonotoneMatching.audit_transfer,
    `MonotoneMatching.audit_clique]
  let newMatching := [
    `MonotoneMatching.audit_full]
  let checks := common ++ original ++ bothCliques ++ originalClique ++ newHosts ++ newClique ++ newMatching
  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root `MonotoneMatching.matching_lower_bound
      | throwError "Incomplete traversal from {root}"
    logInfo m!"{root}"
    for n in checks do
      let expected :=
        if common.contains n then true
        else if original.contains n then root == `MonotoneMatching.matching_lower_bound || root == `MonotoneMatching.clique_complexity
        else if bothCliques.contains n then root == `MonotoneMatching.clique_complexity || root == `MonotoneMatching.audit_corollary
        else if originalClique.contains n then root == `MonotoneMatching.clique_complexity
        else if newHosts.contains n then root == `MonotoneMatching.audit_matching || root == `MonotoneMatching.audit_corollary
        else if newClique.contains n then root == `MonotoneMatching.audit_corollary
        else root == `MonotoneMatching.audit_matching
      unless seen.contains n == expected do throwError "Unexpected dependency {n} from {root}"
      if seen.contains n then logInfo m!"  {n}"

#print axioms MonotoneMatching.blowUp_hard
#print axioms MonotoneMatching.HardToSeparate.split
#print axioms MonotoneMatching.exists_hard_graph
#print axioms MonotoneMatching.separation_lower_bound
#print axioms MonotoneMatching.degree_three_lower_bound
#print axioms MonotoneMatching.matching_lower_bound
#print axioms MonotoneMatching.MonotoneCircuit.DecidesClique.exists_circuit_matching
#print axioms MonotoneMatching.clique_lower_bound
#print axioms MonotoneMatching.clique_upper_bound
#print axioms MonotoneMatching.clique_complexity
#print axioms MonotoneMatching.audit_input
#print axioms MonotoneMatching.audit_star
#print axioms MonotoneMatching.audit_parts
#print axioms MonotoneMatching.audit_pack
#print axioms MonotoneMatching.audit_charge
#print axioms MonotoneMatching.audit_transfer
#print axioms MonotoneMatching.audit_clique
#print axioms MonotoneMatching.audit_full
#print axioms MonotoneMatching.audit_unpadded
#print axioms MonotoneMatching.audit_hosts
#print axioms MonotoneMatching.audit_matching
#print axioms MonotoneMatching.audit_corollary
