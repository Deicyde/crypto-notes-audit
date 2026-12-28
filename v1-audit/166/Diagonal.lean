import Original

/- Based in part on Note 166 by Anthropic PBC (CC0 1.0), especially
Doubling.lean and BetterExponent.lean. The projection below changes the
cover and keeps both lifts exactly. The order of the steps is by diagonal. -/
namespace TwoWayAutomata
open BoolMatrix LinearRelation Module Finset
variable {F V H : Type} [Field F] [AddCommGroup V] [Module F V]

/-- A path can leave S only for T ∖ S, from which it cannot return. -/
def NoReturn (S T : Set H) (A : BoolMatrix H) : Prop :=
  ∀ x y, (x, y) ∈ A → (x ∈ S → y ∈ S ∨ (y ∈ T ∧ y ∉ S)) ∧
    ((x ∈ T ∧ x ∉ S) → y ∈ T ∧ y ∉ S)

variable {S T : Set H} {A B : BoolMatrix H}

theorem audit_closed (a : NoReturn S T A) (b : NoReturn S T B) : NoReturn S T (A * B) := by
  rintro x z ⟨y, h, k⟩
  have := a x y h
  have := b y z k
  grind

theorem audit_project (a : NoReturn S T A) (b : NoReturn S T B) :
    (A * B).restrict S = A.restrict S * B.restrict S := by
  ext ⟨x, z⟩
  simp only [mem_restrict, BoolMatrix.mem_mul]
  constructor
  · rintro ⟨y, xy, yz⟩
    have mid : y ∈ S := by
      rcases (a _ _ xy).1 x.2 with h | h
      · exact h
      · exact ((b _ _ yz).2 h).2 z.2 |>.elim
    exact ⟨⟨y, mid⟩, xy, yz⟩
  · rintro ⟨y, xy, yz⟩
    exact ⟨y.1, xy, yz⟩

/-- Pull back the semigroup of allowed matrices and take the middle block. -/
def audit_cover [Finite H] (C : LinearCover F V H) (S T : Set H) : LinearCover F V S where
  Lifts x M := ∃ A, C.Lifts x A ∧ NoReturn S T A ∧ A.restrict S = M
  lifts_mul := by
    rintro x y _ _ ⟨A, hx, ha, rfl⟩ ⟨B, hy, hb, rfl⟩
    exact ⟨A * B, C.lifts_mul hx hy, audit_closed ha hb, audit_project ha hb⟩
  exists_lift := by
    intro M hM
    obtain ⟨x, hx⟩ := C.exists_lift (extend_mem hM)
    refine ⟨x, M.extend, hx, ?_, ?_⟩
    · intro u v e
      obtain ⟨hu, hv, _⟩ := mem_extend.1 e
      exact ⟨fun _ => .inl hv, fun h => (h.2 hu).elim⟩
    · ext ⟨x, y⟩
      simp only [mem_restrict, mem_extend]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.2, y.2, h⟩⟩
  reverses := by
    rintro x y _ _ ⟨A, hx, _, rfl⟩ ⟨B, hy, _, rfl⟩ le ⟨u, v⟩ h
    exact C.reverses hx hy le (show (u.1, v.1) ∈ B from h)

theorem audit_stage {n : ℕ} {hub : Hub H n} {P : Finset (H × H)} (hP : P ⊆ hub.edges)
    (S : Set H) : NoReturn S (↑hub.targets) (hub.stage P) := by
  intro x y e
  rcases ((Hub.mem_stage hub).1 e) with ⟨rfl, _⟩ | edge
  · exact ⟨fun h => .inl h, id⟩
  have ends := mem_product.1 (hP edge)
  refine ⟨fun _ => ?_, fun h => (hub.disjoint x ends.1 h.1).elim⟩
  by_cases hy : y ∈ S
  · exact .inl hy
  · exact .inr ⟨ends.2, hy⟩

section
variable [Finite H] {C : LinearCover F V H} {n h c : ℕ}
theorem audit_step [DecidableEq H] (ih : EdgesLose F V h c) {hub : Hub H n} {P : Finset (H × H)} {u v : H}
    (hP' : insert (u, v) P ⊆ hub.edges) {S : Set H} (wide : h ≤ Nat.card S) (hu : u ∈ S) (hv : v ∈ S) (hz : hub.z ∉ S)
    (gone : ∀ p ∈ P, p.1 ∈ S → p.2 ∉ S) {q q' : LinearRelation F V}
    (hq : C.IdempotentLift q (hub.stage P)) (hq' : C.Lifts q' (hub.stage (insert (u, v) P))) : c ≤ loss q q' := by
  obtain ⟨huv, hP⟩ := insert_subset_iff.1 hP'
  let u' : S := ⟨u, hu⟩
  let v' : S := ⟨v, hv⟩
  have distinct : u' ≠ v' := fun h =>
    hub.disjoint u (mem_product.1 huv).1 ((show u = v from congrArg Subtype.val h) ▸ (mem_product.1 huv).2)
  have before : (hub.stage P).restrict S = 1 := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have := gone (x, y)
    simp only [mem_restrict, Hub.mem_stage, BoolMatrix.mem_one, Subtype.mk.injEq]
    grind
  have after : (hub.stage (insert (u, v) P)).restrict S = addEdge u' v' := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have := gone (x, y)
    simp only [mem_restrict, Hub.mem_stage, mem_addEdge, mem_insert, Prod.mk.injEq, Subtype.mk.injEq, u', v']
    grind

  let D := audit_cover C S (↑hub.targets)
  have l : D.IdempotentLift q 1 := ⟨hq.idempotent, _, hq.lifts, audit_stage hP S, before⟩
  have r : D.Lifts q' (addEdge u' v') := ⟨_, hq', audit_stage hP' S, after⟩
  exact ih D wide l distinct r

end

variable [Finite V]

/-- A square of arbitrary side, with ties allowed within a diagonal. -/
theorem audit_diagonal {n h : ℕ} (hh : n + n + 1 ≤ h) {c : ℕ → ℕ} (ih : ∀ m, 1 ≤ m → m + 1 ≤ n + n → EdgesLose F V (h - m) (c m))
    {bound : ℕ} (hb : ∀ x, ∑ i : Fin n, ∑ k : Fin n, c (i + k + 1) ≤ 2 * n * x → bound ≤ x) : EdgesLose F V h bound := by
  intro H _ C e₀ a u₀ v₀ hH he₀ huv ha
  classical
  let lane : Fin (n + n + 1) ↪ H := (Fin.castLEEmb (hh.trans hH)).trans (Finite.equivFin H).symm.toEmbedding
  let source : Fin n ↪ H := ⟨fun i => lane ⟨i, by omega⟩, fun i j e => by simpa [Fin.ext_iff] using e⟩
  let target : Fin n ↪ H := ⟨fun k => lane ⟨n + k, by omega⟩, fun i j e => by simpa [Fin.ext_iff] using e⟩
  let z : H := lane ⟨n + n, by omega⟩
  have st (i k) : source i ≠ target k := fun e => by have := congrArg Fin.val (lane.injective e); simp at this; omega
  have sz (i) : source i ≠ z := fun e => by have := congrArg Fin.val (lane.injective e); simp at this; omega
  have tz (k) : target k ≠ z := fun e => by have := congrArg Fin.val (lane.injective e); simp at this; omega
  let hub : Hub H n :=
    { sources := univ.map source, targets := univ.map target, z := z
      card_sources := by simp, card_targets := by simp
      disjoint := by simpa using fun i k => (st i k).symm
      z_notMem_sources := by simpa using sz
      z_notMem_targets := by simpa using tz }
  let row : H → ℕ := Function.extend source Fin.val 0
  let column : H → ℕ := Function.extend target Fin.val 0
  have row_source (i) : row (source i) = i := source.injective.extend_apply ..
  have column_target (k) : column (target k) = k := target.injective.extend_apply ..
  have ends {p} (hp : p ∈ hub.edges) : ∃ i k, p = (source i, target k) := by
    obtain ⟨hu, hv⟩ := mem_product.1 hp
    obtain ⟨i, -, hi⟩ := mem_map.1 hu
    obtain ⟨k, -, hk⟩ := mem_map.1 hv
    exact ⟨i, k, Prod.ext hi.symm hk.symm⟩
  obtain ⟨e, he, cheap⟩ := he₀.exists_all_edges huv ha
  obtain ⟨Z, atMost, detours⟩ := hub.exists_detours cheap
  refine hb _ (le_trans (le_of_eq ?_) ((hub.sum_le_codim he detours (fun p => row p.1 + column p.2)
    (fun p => c (row p.1 + column p.2 + 1)) ?_).trans atMost))
  · simp only [Hub.edges, hub, sum_product, sum_map, row_source, column_target]
  intro P p hP' new earlier q q' hq hq'
  obtain ⟨hp, hP⟩ := insert_subset_iff.1 hP'
  obtain ⟨i, k, rfl⟩ := ends hp
  simp only [row_source, column_target] at earlier ⊢
  let ignored : Finset H := insert z ((Iio i).map source ∪ (Iio k).map target)
  have few : #ignored ≤ i + k + 1 := (card_insert_le _ _).trans <| Nat.succ_le_succ <| (card_union_le _ _).trans <| by
    rw [card_map, card_map, Fin.card_Iio, Fin.card_Iio]
  have keeps_source (j) : source j ∉ ignored ↔ i ≤ j := by simp [ignored, sz, (st j _).symm]
  have keeps_target (j) : target j ∉ ignored ↔ k ≤ j := by simp [ignored, tz, st]
  refine audit_step (ih (i + k + 1) (by omega) (by omega)) hP' (S := (↑ignored : Set H)ᶜ) ?_
    ((keeps_source i).2 le_rfl) ((keeps_target k).2 le_rfl) (fun hz => hz (mem_insert_self _ _)) ?_ hq hq'
  · have := Set.ncard_add_ncard_compl (↑ignored : Set H)
    rw [Set.ncard_coe_finset] at this
    rw [Nat.card_coe_set_eq]
    omega
  · intro p old kept kept'
    obtain ⟨i', k', rfl⟩ := ends (hP old)
    have hi : i.1 ≤ i'.1 := (keeps_source i').1 kept
    have hk : k.1 ≤ k'.1 := (keeps_target k').1 kept'
    have := earlier _ old
    simp only [row_source, column_target] at this
    obtain rfl : i' = i := Fin.ext (by omega)
    obtain rfl : k' = k := Fin.ext (by omega)
    exact new old

theorem audit_wider {k h c : ℕ} (le : k ≤ h) (old : EdgesLose F V k c) : EdgesLose F V h c := by
  intro H _ C e a u v many he ne ha
  exact old C (le.trans many) he ne ha

/-- The three integer base estimates use the same projection. -/
theorem audit_seven : EdgesLose F V 7 2 := by
  refine audit_diagonal (n := 3) (c := fun _ => 1) (by decide)
    (fun _ _ _ => edgesLose_one _) ?_
  intro x hx
  norm_num [Fin.sum_univ_three] at hx
  omega

theorem audit_nine : EdgesLose F V 9 3 := by
  refine audit_diagonal (n := 4) (c := fun m => if m ≤ 2 then 2 else 1) (by decide) ?_ ?_
  · intro m _ _
    split
    · exact audit_wider (by omega : 7 ≤ 9 - m) audit_seven
    · exact edgesLose_one _
  · intro x hx
    norm_num [Fin.sum_univ_four] at hx
    omega

theorem audit_twelve : EdgesLose F V 12 4 := by
  refine audit_diagonal (n := 3) (c := fun m => if m ≤ 3 then 3 else 2) (by decide) ?_ ?_
  · intro m _ _
    split
    · exact audit_wider (by omega : 9 ≤ 12 - m) audit_nine
    · exact audit_wider (by omega : 7 ≤ 12 - m) audit_seven
  · intro x hx
    norm_num [Fin.sum_univ_three] at hx
    omega

/-- A rational certificate at 49/60. -/
theorem audit_sum : (12 : ℝ) ≤ ∑ i : Fin 6, ∑ j : Fin 6, ((2 : ℝ) ^ (-7 / 24 : ℝ)) ^ (i + j + 1 : ℕ) := by
  have base : (49 / 60 : ℝ) ≤ 2 ^ (-7 / 24 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 24) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_mul_natCast zero_le_two]
    norm_num
  calc (12 : ℝ) ≤ ∑ i : Fin 6, ∑ j : Fin 6, (49 / 60 : ℝ) ^ (i + j + 1 : ℕ) := by
        simp only [Fin.sum_univ_six]
        norm_num
       _ ≤ _ := by gcongr

theorem audit_seed (h : ℕ) (small : h ≤ 12) :
    EdgesLose F V h ⌈(2 : ℝ) ^ (7 * (h - 6 : ℝ) / 24)⌉₊ := by
  intro H _ C e a u v many he ne ha
  apply Nat.ceil_le.2
  have cast : (h : ℝ) ≤ 12 := by exact_mod_cast small
  by_cases tiny : h ≤ 6
  · have ht : (h : ℝ) ≤ 6 := by exact_mod_cast tiny
    exact (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)).trans
      (by exact_mod_cast edgesLose_one h C many he ne ha)
  by_cases few : h ≤ 8
  · have hf : (h : ℝ) ≤ 8 := by exact_mod_cast few
    have base := audit_seven C (by omega) he ne ha
    calc _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
         _ ≤ _ := by rw [Real.rpow_one]; exact_mod_cast base
  by_cases mid : h ≤ 11
  · have hm : (h : ℝ) ≤ 11 := by exact_mod_cast mid
    have base := audit_nine C (by omega) he ne ha
    calc _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
         _ ≤ 3 := by
           refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
           rw [← Real.rpow_mul_natCast zero_le_two]
           norm_num
         _ ≤ _ := by exact_mod_cast base
  have base := audit_twelve C (by omega) he ne ha
  calc _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
       _ ≤ 4 := by norm_num
       _ ≤ _ := by exact_mod_cast base

/-- A single induction with diagrams of side six above the base cases. -/
theorem audit_loss (h : ℕ) : EdgesLose F V h ⌈(2 : ℝ) ^ (7 * (h - 6 : ℝ) / 24)⌉₊ := by
  induction h using Nat.strong_induction_on with | _ h ih
  obtain small | large := le_or_gt h 12
  · exact audit_seed h small
  refine audit_diagonal (n := 6) (by omega) (fun m _ _ => ih (h - m) (by omega)) fun x hx => Nat.ceil_le.2 ?_
  have term (i j : Fin 6) : (2 : ℝ) ^ (7 * (h - 6 : ℝ) / 24) * ((2 : ℝ) ^ (-7 / 24 : ℝ)) ^ (i + j + 1 : ℕ) ≤
      ⌈(2 : ℝ) ^ (7 * ((h - (i + j + 1) : ℕ) - 6 : ℝ) / 24)⌉₊ := by
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos, Nat.cast_sub (by omega)]
    congr 1
    ring
  have : (2 : ℝ) ^ (7 * (h - 6 : ℝ) / 24) * 12 ≤ 12 * x :=
    calc _ ≤ _ := mul_le_mul_of_nonneg_left audit_sum (by positivity)
      _ ≤ ∑ i : Fin 6, ∑ j : Fin 6, (⌈(2 : ℝ) ^ (7 * ((h - (i + j + 1) : ℕ) - 6 : ℝ) / 24)⌉₊ : ℝ) := by
        simp only [mul_sum]
        exact sum_le_sum fun i _ => sum_le_sum fun j _ => term i j
      _ ≤ _ := by exact_mod_cast hx
  linarith

/-- At nine lanes, the rounded-down first exponent must be checked separately. -/
theorem audit_dimensions {h : ℕ} (hh : 2 ≤ h) (C : LinearCover F V (Fin h)) :
    2 ^ ((h - 2) / 7) ≤ finrank F V ∧ (2 : ℝ) ^ (7 * (h - 6 : ℝ) / 24) ≤ finrank F V := by
  have card : Nat.card (Fin h) = h := by simp
  have many : 2 ≤ Nat.card (Fin h) := by omega
  have improved := Nat.ceil_le.1 (EdgesLose.le_finrank (audit_loss h) C card.ge many)
  refine ⟨?_, improved⟩
  by_cases few : h ≤ 8
  · rw [show (h - 2) / 7 = 0 by omega, pow_zero]
    exact EdgesLose.le_finrank (edgesLose_one h) C card.ge many
  by_cases nine : h = 9
  · have bound := EdgesLose.le_finrank audit_nine C (by omega) many
    subst h
    norm_num
    omega
  have num : 24 * ((h - 2) / 7) + 42 ≤ 7 * h := by omega
  have hn : 24 * (((h - 2) / 7 : ℕ) : ℝ) + 42 ≤ 7 * (h : ℝ) := by exact_mod_cast num
  have old : (2 : ℝ) ^ ((h - 2) / 7 : ℕ) ≤ finrank F V := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans improved
  exact_mod_cast old

/-- Feed in the paper's coordinate equations exactly as stated. -/
def AuditStrong : Prop :=
  ∀ (h : ℕ) [NeZero h], 2 ≤ h → ∀ Γ ⊇ fourLetters h, ∀ (s : ℕ) (M : TwoDFA Γ (Fin s)),
    M.accepts = Live Γ → (2 : ℝ) ^ (7 * (h - 6 : ℝ) / 24 - 1) ≤ s

theorem audit_transfer (det : DeterminismGivesEquations) : LivenessLowerBound ∧ BetterExponent ∧ AuditStrong := by
  have both (h : ℕ) [NeZero h] (hh : 2 ≤ h) (Γ : Set (BoolMatrix (Fin h))) (four : fourLetters h ⊆ Γ)
      (s : ℕ) (M : TwoDFA Γ (Fin s)) (hM : M.accepts = Live Γ) :
      2 ^ ((h - 2) / 7) ≤ 2 * s ∧ (2 : ℝ) ^ (7 * (h - 6 : ℝ) / 24 - 1) ≤ s := by
    obtain ⟨S, works⟩ := det Γ s M
    obtain ⟨C⟩ := S.nonempty_cover hh Subtype.val (by simpa using four) fun w => by
      rw [works, hM]
      exact not_not
    obtain ⟨old, improved⟩ := audit_dimensions hh C
    rw [finrank_fin_fun] at old improved
    refine ⟨old, ?_⟩
    rw [Nat.cast_mul, Nat.cast_two] at improved
    rw [Real.rpow_sub_one two_ne_zero]
    linarith
  refine ⟨fun h _ hh Γ four s M hM => (both h hh Γ four s M hM).1, ?_,
    fun h _ hh Γ four s M hM => (both h hh Γ four s M hM).2⟩
  intro h _ hh Γ four s M hM
  have pos : (0 : ℝ) ≤ h := by positivity
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans (both h hh Γ four s M hM).2

theorem audit_both : LivenessLowerBound ∧ BetterExponent ∧ AuditStrong :=
  audit_transfer determinism_gives_equations

end TwoWayAutomata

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
    `TwoWayAutomata.liveness_lower_bound,
    `TwoWayAutomata.better_exponent,
    `TwoWayAutomata.audit_transfer,
    `TwoWayAutomata.audit_both]
  let common := [
    `TwoWayAutomata.BoolMatrix.exists_word,
    `TwoWayAutomata.LinearSystem.Solvable.replace,
    `TwoWayAutomata.LinearSystem.cover,
    `TwoWayAutomata.LinearSystem.nonempty_cover,
    `TwoWayAutomata.LinearRelation.le_sandwich_of_loss_eq_zero,
    `TwoWayAutomata.LinearRelation.loss_conj_le,
    `TwoWayAutomata.LinearCover.MinimalLift.exists_conj,
    `TwoWayAutomata.LinearCover.IdempotentLift.exists_all_edges,
    `TwoWayAutomata.LinearRelation.fix_sandwich_omega_le,
    `TwoWayAutomata.Hub.exists_detours,
    `TwoWayAutomata.Hub.sum_le_codim,
    `TwoWayAutomata.edgesLose_one,
    `TwoWayAutomata.EdgesLose.le_finrank]
  let machine := [
    `TwoWayAutomata.TwoDFA.notMem_accepts_iff,
    `TwoWayAutomata.TwoDFA.solvable_equations,
    `TwoWayAutomata.TwoDFA.finrank_cut]
  let upstream := [
    `TwoWayAutomata.LinearCover.IdempotentLift.exists_restriction,
    `TwoWayAutomata.LinearCover.restrict,
    `TwoWayAutomata.EdgesLose.step]
  let plain := [
    `TwoWayAutomata.EdgesLose.sixteen,
    `TwoWayAutomata.EdgesLose.double,
    `TwoWayAutomata.edgesLose_two_pow,
    `TwoWayAutomata.LinearCover.two_pow_le_finrank,
    `TwoWayAutomata.LinearSystem.two_pow_le_finrank,
    `TwoWayAutomata.two_pow_le_states]
  let sharper := [
    `TwoWayAutomata.EdgesLose.rows,
    `TwoWayAutomata.ten_le_sum,
    `TwoWayAutomata.edgesLose_rpow,
    `TwoWayAutomata.LinearCover.rpow_le_finrank,
    `TwoWayAutomata.LinearSystem.rpow_le_finrank]
  let newSteps := [
    `TwoWayAutomata.audit_closed,
    `TwoWayAutomata.audit_project,
    `TwoWayAutomata.audit_cover,
    `TwoWayAutomata.audit_stage,
    `TwoWayAutomata.audit_step,
    `TwoWayAutomata.audit_diagonal,
    `TwoWayAutomata.audit_seven,
    `TwoWayAutomata.audit_nine,
    `TwoWayAutomata.audit_twelve,
    `TwoWayAutomata.audit_seed,
    `TwoWayAutomata.audit_sum,
    `TwoWayAutomata.audit_loss,
    `TwoWayAutomata.audit_dimensions]
  let coordinate := [
    `TwoWayAutomata.LinearSystem.exists_coordinates,
    `TwoWayAutomata.determinism_gives_equations]
  let unused := [
    `TwoWayAutomata.equations_lower_bound,
    `TwoWayAutomata.exponential_gap,
    `TwoWayAutomata.short_words_equations]
  let checks := common ++ machine ++ upstream ++ plain ++ sharper ++ newSteps ++ coordinate ++ unused
  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root `TwoWayAutomata.liveness_lower_bound
      | throwError "Incomplete traversal from {root}"
    logInfo m!"{root}"
    for n in checks do
      let expected :=
        if common.contains n then true
        else if machine.contains n then root != `TwoWayAutomata.audit_transfer
        else if upstream.contains n then root == `TwoWayAutomata.liveness_lower_bound || root == `TwoWayAutomata.better_exponent
        else if plain.contains n then root == `TwoWayAutomata.liveness_lower_bound
        else if sharper.contains n then root == `TwoWayAutomata.better_exponent
        else if newSteps.contains n then root == `TwoWayAutomata.audit_both || root == `TwoWayAutomata.audit_transfer
        else if coordinate.contains n then root == `TwoWayAutomata.audit_both
        else false
      unless seen.contains n == expected do throwError "Unexpected proof dependency status for {n} from {root}"
      if seen.contains n then logInfo m!"  {n}"

#print axioms TwoWayAutomata.liveness_lower_bound
#print axioms TwoWayAutomata.better_exponent
#print axioms TwoWayAutomata.determinism_gives_equations
#print axioms TwoWayAutomata.equations_lower_bound
#print axioms TwoWayAutomata.exponential_gap
#print axioms TwoWayAutomata.exponential_gap_binary
#print axioms TwoWayAutomata.exponential_gap_two_way
#print axioms TwoWayAutomata.sakoda_sipser
#print axioms TwoWayAutomata.sakoda_sipser_two_way
#print axioms TwoWayAutomata.exponential_suffices
#print axioms TwoWayAutomata.audit_project
#print axioms TwoWayAutomata.audit_cover
#print axioms TwoWayAutomata.audit_step
#print axioms TwoWayAutomata.audit_diagonal
#print axioms TwoWayAutomata.audit_seed
#print axioms TwoWayAutomata.audit_sum
#print axioms TwoWayAutomata.audit_loss
#print axioms TwoWayAutomata.audit_dimensions
#print axioms TwoWayAutomata.audit_transfer
#print axioms TwoWayAutomata.audit_both
