import Original
/-!
# Note 213. Coverage even when neither side is full.
The subgroup condition here requires 2d−3 outsiders, with a floor of one for
p = 2 and two for odd p. We check up to min(3,q−1) deletions.
-/
namespace AdditiveBases
open Finset Classical
variable {K E : Type} [AddCommGroup K] [DecidableEq E] {p : ℕ} [Fact p.Prime]
  {v : E → K} {R T U : Finset E} {x : K}

omit [DecidableEq E] [Fact p.Prime] in
theorem audit_period_span (nz : ∏ e ∈ R, factor p (v e) ≠ 0) :
    periods (∏ e ∈ R, factor p (v e)) ≤ generated v R := by
  obtain ⟨y, hy⟩ := Finsupp.ne_iff.1 (mt AddMonoidAlgebra.coeff_eq_zero.1 nz)
  intro g hg
  have a := subsetSums_subset_generated (v := v) subset_rfl (mem_subsetSums_of_covered hy)
  have b := subsetSums_subset_generated (v := v) subset_rfl
    (mem_subsetSums_of_covered ((hg y).trans_ne hy))
  simpa using sub_mem b a

omit [DecidableEq E] [Fact p.Prime] in
theorem audit_miss (sub : R ⊆ U) (miss : x ∉ subsetSums v U)
    (nz : ∏ e ∈ R, factor p (v e) ≠ 0) : periods (∏ e ∈ R, factor p (v e)) ≠ ⊤ := by
  intro full
  obtain ⟨y, hy⟩ := Finsupp.ne_iff.1 (mt AddMonoidAlgebra.coeff_eq_zero.1 nz)
  have per : x - y ∈ periods (∏ e ∈ R, factor p (v e)) := full ▸ AddSubgroup.mem_top _
  have mem := mem_subsetSums_of_covered ((per y).trans_ne hy)
  rw [add_sub_cancel] at mem
  obtain ⟨s, hs, e⟩ := mem
  exact miss ⟨s, hs.trans sub, e⟩

variable [Finite K]

omit [DecidableEq E] in
theorem audit_short (grp : IsPGroup p (Multiplicative K)) (sub : R ⊆ U)
    (miss : x ∉ subsetSums v U) (nz : ∏ e ∈ R, factor p (v e) ≠ 0) : #R < davenport K := by
  by_contra! full
  obtain ⟨s, hs, e⟩ := covers_all grp nz full x
  exact miss ⟨s, hs.trans sub, e⟩

theorem audit_block (grp : IsPGroup p (Multiplicative K)) (sub : R ⊆ U)
    (miss : x ∉ subsetSums v U) (size : davenport K ≤ #R + 1)
    {e : E} (he : e ∈ U) (out : e ∉ R) : v e ∈ periods (∏ i ∈ R, factor p (v i)) := by
  apply mem_periods
  rw [← prod_insert out (f := fun i => factor p (v i))]
  by_contra nz
  have h := audit_short grp (insert_subset he sub) miss nz
  rw [card_insert_of_notMem out] at h
  omega

/- Each first difference of a product one factor short of full length is constant. -/
omit [DecidableEq E] in
theorem audit_affine (grp : IsPGroup p (Multiplicative K)) (v : E → K)
    (size : davenport K ≤ #T + 2) (b y z : K) :
    let h := factor p b * ∏ i ∈ T, factor p (v i)
    h.coeff (z + b) - h.coeff z = h.coeff (y + b) - h.coeff y := by
  intro h
  have per : z - y ∈ periods (factor p b * h) := by
    apply mem_periods
    simpa [h] using olson grp ((z - y) ::ₘ b ::ₘ b ::ₘ T.val.map v) (by simp; omega)
  have eq := per (y + b)
  rw [show y + b + (z - y) = z + b by abel, coeff_factor_mul b _ h, coeff_factor_mul b _ h,
      show -b + (z + b) = z by abel, show -b + (y + b) = y by abel] at eq
  simpa using congrArg Neg.neg eq

/- When b leaves the subgroup containing the support of g, its difference h
has opposite values at y and y+b. A second period outside the subgroup
forces these values to agree, as does characteristic two. -/
omit [DecidableEq E] [Finite K] in
theorem audit_reflect {L : AddSubgroup K} {g : GroupRing p K} {b : K}
    (out : b ∉ L) (support : ∀ z, g.coeff z ≠ 0 → z ∈ L) (nz : g ≠ 0)
    (aff : ∀ y z, (factor p b * g).coeff (z + b) - (factor p b * g).coeff z =
      (factor p b * g).coeff (y + b) - (factor p b * g).coeff y)
    (extra : p = 2 ∨ ∃ w ∉ L, w ∈ periods (factor p b * g)) :
    b ∈ periods (factor p b * g) := by
  let h := factor p b * g
  obtain ⟨y, hy⟩ := Finsupp.ne_iff.1 (mt AddMonoidAlgebra.coeff_eq_zero.1 nz)
  have flip (z : K) (hz : z ∈ L) : h.coeff z = -g.coeff z ∧ h.coeff (z + b) = g.coeff z := by
    have lo : g.coeff (-b + z) = 0 := by
      by_contra ne
      exact out (by simpa using sub_mem hz (support _ ne))
    have hi : g.coeff (z + b) = 0 := by
      by_contra ne
      exact out (by simpa using sub_mem (support _ ne) hz)
    simp [h, coeff_factor_mul, lo, hi, show -b + (z + b) = z by abel]
  obtain ⟨a, c⟩ := flip y (support y hy)
  have eq : h.coeff (y + b) = h.coeff y := by
    rcases extra with two | ⟨w, hw, per⟩
    · subst p
      rw [c, a, eq_neg_iff_add_eq_zero, ← two_mul]
      have : (2 : ZMod 2) = 0 := by simpa using (ZMod.natCast_self 2)
      rw [this, zero_mul]
    have zero : g.coeff (y + w) = 0 := by
      by_contra ne
      exact hw (by simpa using sub_mem (support _ ne) (support _ hy))
    have pw : h.coeff (y + w) = h.coeff y := per y
    have vz : -b + (y + w) ∈ L := by
      apply support
      simpa [h, coeff_factor_mul, zero] using pw.trans_ne (a.trans_ne (neg_ne_zero.mpr hy))
    obtain ⟨j, k⟩ := flip _ vz
    rw [show -b + (y + w) + b = y + w by abel] at k
    have r := aff y (-b + (y + w))
    change h.coeff _ - h.coeff _ = h.coeff _ - h.coeff _ at r
    rw [show -b + (y + w) + b = y + w by abel, j, ← k, pw, a, c] at r
    rw [c, a]
    have sq : (g.coeff y + g.coeff y) * (g.coeff y + g.coeff y) = 0 := by
      linear_combination -g.coeff y * r
    exact eq_neg_iff_add_eq_zero.mpr (mul_self_eq_zero.mp sq)
  intro z
  exact sub_eq_zero.mp ((aff y z).trans (sub_eq_zero.mpr eq))

/-- The small floors are needed because a single outsider does not fill a
quotient of order three. We retain the value one in characteristic two. -/
def AuditFloor (p : ℕ) : ℕ := if p = 2 then 1 else 2

theorem audit_pair [Fintype E] (grp : IsPGroup p (Multiplicative K))
    (many : ∀ L : AddSubgroup K, L ≠ ⊤ → AuditFloor p ≤ #{e | v e ∉ L})
    (all : ∀ i, i ∈ R ∪ T ∨ v i = 0)
    (dis : Disjoint R T) (f : ∏ i ∈ R, factor p (v i) ≠ 0)
    (g : ∏ i ∈ T, factor p (v i) ≠ 0)
    (order : #T ≤ #R) (large : 2 * davenport K - 3 ≤ #R + #T)
    (x : K) : x ∈ subsetSums v (R ∪ T) := by
  classical
  by_contra miss
  have short := audit_short grp subset_union_left miss f
  let L := periods (∏ i ∈ R, factor p (v i))
  have small : L ≠ ⊤ := audit_miss subset_union_left miss f
  have inside (i : E) (hi : i ∈ T) : v i ∈ L :=
    audit_block grp subset_union_left miss (by omega) (mem_union_right _ hi) (disjoint_right.mp dis hi)
  have left (i : E) (hi : v i ∉ L) : i ∈ R := by
    rcases all i with u | u
    · exact (mem_union.mp u).resolve_right (fun ht => hi (inside i ht))
    · exact (hi (u ▸ L.zero_mem)).elim
  let D := univ.filter fun i => v i ∉ L
  have count : AuditFloor p ≤ #D := many L small
  obtain ⟨e, he⟩ := card_pos.mp (lt_of_lt_of_le (by unfold AuditFloor; split <;> omega) count)
  have out : v e ∉ L := (mem_filter.mp he).2
  have er := left e out
  have et := disjoint_left.mp dis er
  have inL : generated v T ≤ L := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨i, hi, rfl⟩
    exact inside i hi)
  let h := ∏ i ∈ insert e T, factor p (v i)
  have nz : h ≠ 0 := by
    intro z
    have shift := mem_periods (show factor p (v e) * (∏ i ∈ T, factor p (v i)) = 0 by
      rw [← prod_insert et (f := fun i => factor p (v i))]; exact z)
    exact out (inL (audit_period_span g shift))
  have more := audit_miss (insert_subset (mem_union_left T er) subset_union_right) miss nz
  have rest (i : E) (hi : i ∈ R) (ne : i ≠ e) : v i ∈ periods h :=
    audit_block grp (insert_subset (mem_union_left T er) subset_union_right) miss
      (by rw [card_insert_of_notMem et]; omega) (mem_union_left T hi)
      (by simp [ne, disjoint_left.mp dis hi])
  have same : v e ∈ periods h := by
    dsimp only [h]
    rw [prod_insert et]
    refine audit_reflect out (fun z hz => inL (subsetSums_subset_generated subset_rfl
      (mem_subsetSums_of_covered hz))) g (audit_affine grp v (by omega) (v e)) ?_
    by_cases two : p = 2
    · exact Or.inl two
    simp [AuditFloor, two] at count
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #(D.erase e) by rw [card_erase_of_mem he]; omega)
    obtain ⟨ne, hd⟩ := mem_erase.mp hi
    have io : v i ∉ L := (mem_filter.mp hd).2
    right
    refine ⟨v i, io, ?_⟩
    rw [← prod_insert et (f := fun i => factor p (v i))]
    exact rest i (left i io) ne
  have gen : generated v R ≤ periods h := by
    apply (AddSubgroup.closure_le _).2
    rintro _ ⟨i, hi, rfl⟩
    by_cases ne : i = e
    · rwa [ne]
    exact rest i hi ne
  have bad := many (periods h) more
  have empty : univ.filter (fun i => v i ∉ periods h) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have ng := (mem_filter.mp hi).2
    exact ng (gen (by
      by_cases hl : v i ∈ L
      · exact audit_period_span f hl
      exact mem_generated (left i hl)))
  rw [empty, card_empty] at bad
  unfold AuditFloor at bad
  split at bad <;> omega

/-- A version of Theorem 5.2 allowing two fewer outsiders down to the small floor. -/
theorem audit_subgroups {Γ : Type} [AddCommGroup Γ] [Finite Γ]
    (grp : IsPGroup p (Multiplicative Γ)) (B : Multiset Γ)
    (many : ∀ H : AddSubgroup Γ, H ≠ ⊤ →
      max (AuditFloor p) (2 * davenport (Γ ⧸ H) - 3) ≤ outside H B) :
    IsAdditiveBasis B := by
  classical
  obtain ⟨k, v, rfl⟩ := exists_family B
  obtain ⟨S, fills, R, T, dis, eq, f, g⟩ := three_parts grp v
  set H := generated v S
  have fill (a : Γ) (ha : a ∈ H) : a ∈ subsetSums v S := fills ▸ ha
  by_cases full : H = ⊤
  · exact (isAdditiveBasis_map.2 fun a => fill a (full ▸ AddSubgroup.mem_top a)).mono
      (Multiset.map_le_map (val_le_iff.2 (subset_univ S)))
  let w := fun e => (v e : Γ ⧸ H)
  have floor (L : AddSubgroup (Γ ⧸ H)) (proper : L ≠ ⊤) :
      AuditFloor p ≤ #{i | w i ∉ L} := by
    have hh : L.comap (QuotientAddGroup.mk' H) ≠ ⊤ := by
      intro top
      apply proper
      apply top_unique
      intro z _
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H z
      exact show a ∈ L.comap (QuotientAddGroup.mk' H) from top ▸ AddSubgroup.mem_top _
    have le := (le_max_left _ _).trans (many _ hh)
    rw [outside_map] at le
    exact le
  have all (i : Fin k) : i ∈ R ∪ T ∨ w i = 0 := by
    rw [eq, mem_compl]
    exact or_iff_not_imp_left.2 fun hi => (QuotientAddGroup.eq_zero_iff _).2 (mem_generated (not_not.mp hi))
  have bound := (le_max_right _ _).trans ((many H full).trans
    (outside_le_card_compl (S := S) fun _ => mem_generated))
  rw [← eq, card_union_of_disjoint dis] at bound
  have sums (z : Γ ⧸ H) : z ∈ subsetSums w (R ∪ T) := by
    rcases le_total #T #R with ord | ord
    · exact audit_pair (isPGroup_quotient grp H) floor all dis f g ord bound z
    · rw [union_comm] at all ⊢
      rw [add_comm (#R)] at bound
      exact audit_pair (isPGroup_quotient grp H) floor all dis.symm g f ord bound z
  apply isAdditiveBasis_map.2
  intro a
  obtain ⟨b, hb, err⟩ := exists_sub_mem_of_mem_subsetSums (v := v) (H := H) (g := a) (sums a)
  rw [eq] at hb
  simpa using add_mem_subsetSums (fill _ err) hb disjoint_compl_right (subset_univ _) (subset_univ _)

omit [DecidableEq E] in
theorem audit_floor_le (grp : IsPGroup p (Multiplicative K)) {y : K} (ne : y ≠ 0) :
    AuditFloor p ≤ davenport K := by
  classical
  have one : 1 ≤ davenport K := by
    by_contra! low
    have z : factor p y = 0 := by simpa using olson grp {y} (by simpa using low)
    have term := congrArg (fun f : GroupRing p K => f.coeff y) z
    simpa [factor, AddMonoidAlgebra.one_def, ne, Ne.symm ne, Finsupp.single_apply] using term
  unfold AuditFloor
  split
  · exact one
  next np =>
    by_contra! low
    have z : factor p y * factor p y = 0 := by
      simpa using olson grp (y ::ₘ {y}) (by simpa using low)
    have term := coeff_factor_mul y y (factor p y)
    rw [z, neg_add_cancel] at term
    have two : (2 : ZMod p) = 0 := by
      simp [factor, AddMonoidAlgebra.one_def, ne, Ne.symm ne, Finsupp.single_apply] at term
      linear_combination term
    have dv : p ∣ 2 := by simpa using (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using two)
    exact np ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp dv)

theorem audit_criterion : CriterionBySubgroups := by
  intro r Γ _ _ prime grp B many
  letI : Fact r.Prime := ⟨prime⟩
  refine audit_subgroups grp B fun H proper => ?_
  obtain ⟨a, ha⟩ : ∃ a : Γ, a ∉ H := by
    by_contra! all
    exact proper (top_unique fun a _ => all a)
  have le := audit_floor_le (y := (a : Γ ⧸ H)) (isPGroup_quotient grp H) (mt (QuotientAddGroup.eq_zero_iff a).mp ha)
  have pos : 0 < AuditFloor r := by unfold AuditFloor; split <;> omega
  specialize many H proper
  omega

theorem audit_outside {Γ : Type} [DecidableEq Γ] (L : Set Γ) (B : Multiset Γ) (xs : List Γ) :
    outside L B ≤ outside L (xs.foldl Multiset.erase B) + xs.length := by
  induction xs generalizing B with
  | nil => simp
  | cons g xs ih =>
    have a := outside_le_outside_erase L B g
    have b := ih (B.erase g)
    rw [List.foldl_cons, List.length_cons]
    omega

/-- On the full pools of Theorem 5.1 any list of at most min(3,q−1) deletions works. -/
theorem audit_delete {q : ℕ} {Γ : Type} [AddCommGroup Γ] [Finite Γ] [DecidableEq Γ]
    (hq : IsPrimePow q) (exponent : AddMonoid.exponent Γ ∣ q)
    (A : Fin (2 * (q - 1)) → Multiset Γ)
    (generates : ∀ i, AddSubgroup.closure {g | g ∈ A i} = ⊤)
    (xs : List Γ) (budget : xs.length ≤ min 3 (q - 1)) :
    IsAdditiveBasis (xs.foldl Multiset.erase (∑ i, A i)) := by
  obtain ⟨r, k, prime, -, power⟩ := (isPrimePow_nat_iff q).1 hq
  letI : Fact r.Prime := ⟨prime⟩
  have grp : IsPGroup r (Multiplicative Γ) := .of_exponent_dvd_pow (exponent.trans power.symm.dvd)
  refine audit_subgroups grp _ fun H proper => ?_
  have each (i) : davenport (Γ ⧸ H) ≤ (q - 1) * outside H (A i) :=
    davenport_le_outside grp (by rwa [Nat.sub_add_cancel hq.pos]) (generates i) H
  have many : 2 * davenport (Γ ⧸ H) ≤ outside H (∑ i, A i) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.sub_pos_of_lt hq.one_lt)
    calc (q - 1) * (2 * davenport (Γ ⧸ H))
      _ = ∑ _ : Fin (2 * (q - 1)), davenport (Γ ⧸ H) := by rw [sum_const, card_fin, smul_eq_mul]; ring
      _ ≤ ∑ i, (q - 1) * outside H (A i) := sum_le_sum fun i _ => each i
      _ = (q - 1) * outside H (∑ i, A i) := by rw [outside_sum, mul_sum]
  have loss := audit_outside H (∑ i, A i) xs
  have bound := hq.one_lt
  have low : 2 * (q - 1) ≤ outside H (∑ i, A i) := by
    rw [outside_sum]
    calc 2 * (q - 1)
      _ = ∑ _ : Fin (2 * (q - 1)), (1 : ℕ) := by simp
      _ ≤ ∑ i, outside H (A i) := by
        refine sum_le_sum fun i _ => ?_
        by_contra! none
        obtain ⟨a, ha⟩ : ∃ a : Γ, a ∉ H := by
          by_contra! all
          exact proper (top_unique fun a _ => all a)
        have le := audit_floor_le (y := (a : Γ ⧸ H)) (isPGroup_quotient grp H) (mt (QuotientAddGroup.eq_zero_iff a).mp ha)
        have bad := each i
        rw [show outside H (A i) = 0 by omega, mul_zero] at bad
        unfold AuditFloor at le
        split at le <;> omega
  have first : AuditFloor r ≤ q - 1 := by
    have div : r ∣ q := by
      rw [← power]
      apply dvd_pow_self
      rintro rfl
      simp at power
      omega
    have le := Nat.le_of_dvd hq.pos div
    have two := prime.two_le
    unfold AuditFloor
    split <;> omega
  omega

theorem audit_sets : UnionOfGeneratingSets := by
  intro q Γ _ _ _ hq exponent A gen
  have := hq.one_lt
  exact ⟨audit_delete hq exponent A gen [] (by simp),
    fun g => audit_delete hq exponent A gen [g] (by simp only [List.length_cons, List.length_nil]; omega)⟩

theorem audit_bases : UnionOfBases := by
  intro q n hq b
  have : NeZero q := ⟨hq.ne_zero⟩
  have exponent : AddMonoid.exponent (Fin n → ZMod q) ∣ q :=
    AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero (ZModModule.char_nsmul_eq_zero q)
  refine (audit_sets q _ hq exponent _ fun i => ?_).1
  refine closure_eq_top_of_span (q := q) ?_
  simpa [sum_singleton_eq_map, Set.range] using (b i).span_eq

end AdditiveBases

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
    `AdditiveBases.criterion_by_subgroups,
    `AdditiveBases.union_of_bases,
    `AdditiveBases.audit_criterion,
    `AdditiveBases.audit_bases]
  let common := [
    `AdditiveBases.isAdditiveBasis_map,
    `AdditiveBases.Admissible.combine,
    `AdditiveBases.Admissible.climb,
    `AdditiveBases.choose_levels,
    `AdditiveBases.isIndependence_nonzeroProduct,
    `AdditiveBases.AtRest.coset,
    `AdditiveBases.covers_coset,
    `AdditiveBases.mul_ne_zero_of_supported,
    `AdditiveBases.three_parts,
    `AdditiveBases.olson,
    `AdditiveBases.covers_all,
    `AdditiveBases.mem_subsetSums_of_covered,
    `AdditiveBases.outside_le_card_compl,
    `AdditiveBases.exists_sub_mem_of_mem_subsetSums,
    `AdditiveBases.add_mem_subsetSums]
  let old := [
    `AdditiveBases.exists_large_half]
  let new := [
    `AdditiveBases.audit_period_span,
    `AdditiveBases.audit_miss,
    `AdditiveBases.audit_short,
    `AdditiveBases.audit_block,
    `AdditiveBases.audit_affine,
    `AdditiveBases.audit_reflect,
    `AdditiveBases.AuditFloor,
    `AdditiveBases.audit_pair,
    `AdditiveBases.audit_subgroups,
    `AdditiveBases.audit_floor_le]
  let oldBases := [
    `AdditiveBases.criterion_by_subgroups,
    `AdditiveBases.union_of_generating_sets]
  let newBases := [
    `AdditiveBases.audit_outside,
    `AdditiveBases.audit_delete,
    `AdditiveBases.audit_sets]
  let bases := [
    `AdditiveBases.davenport_le_outside,
    `AdditiveBases.outside_sum,
    `AdditiveBases.outside_le_outside_erase,
    `AdditiveBases.closure_eq_top_of_span,
    `AdditiveBases.sum_singleton_eq_map]
  let checks := common ++ old ++ new ++ oldBases ++ newBases ++ bases
  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root `AdditiveBases.union_of_bases
      | throwError "Incomplete traversal from {root}"
    logInfo m!"{root}"
    for n in checks do
      let expected :=
        if common.contains n then true
        else if old.contains n then root == `AdditiveBases.criterion_by_subgroups || root == `AdditiveBases.union_of_bases
        else if new.contains n then root == `AdditiveBases.audit_criterion || root == `AdditiveBases.audit_bases
        else if oldBases.contains n then root == `AdditiveBases.union_of_bases || (n == root)
        else if newBases.contains n then root == `AdditiveBases.audit_bases
        else root == `AdditiveBases.union_of_bases || root == `AdditiveBases.audit_bases
      unless seen.contains n == expected do throwError "Unexpected dependency {n} from {root}"
      if seen.contains n then logInfo m!"  {n}"

#print axioms AdditiveBases.choose_levels
#print axioms AdditiveBases.AtRest.coset
#print axioms AdditiveBases.mul_ne_zero_of_supported
#print axioms AdditiveBases.three_parts
#print axioms AdditiveBases.olson
#print axioms AdditiveBases.covers_all
#print axioms AdditiveBases.criterion_by_subgroups
#print axioms AdditiveBases.union_of_generating_sets
#print axioms AdditiveBases.union_of_bases
#print axioms AdditiveBases.additive_basis_conjecture
#print axioms AdditiveBases.audit_period_span
#print axioms AdditiveBases.audit_miss
#print axioms AdditiveBases.audit_short
#print axioms AdditiveBases.audit_block
#print axioms AdditiveBases.audit_affine
#print axioms AdditiveBases.audit_reflect
#print axioms AdditiveBases.audit_pair
#print axioms AdditiveBases.audit_subgroups
#print axioms AdditiveBases.audit_floor_le
#print axioms AdditiveBases.audit_criterion
#print axioms AdditiveBases.audit_outside
#print axioms AdditiveBases.audit_delete
#print axioms AdditiveBases.audit_sets
#print axioms AdditiveBases.audit_bases
