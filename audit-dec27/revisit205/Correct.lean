import Base
import Pairs

noncomputable section
namespace Revisit205
open Finset ThreeQueryLCC
open Cryptography (QueryAlg)

variable {ι F : Type} [Field F] [Fintype ι] [DecidableEq ι] [DecidableEq F]
  {q r s : ℕ} {ρ ε : ℝ} {C : LinearCode F ι}

def covers (M : Finset (Finset ι)) (s : ℕ) : Prop :=
  ∀ Z : Finset ι, #Z ≤ s → ∃ S ∈ M, Disjoint S Z

/-- Minimize before counting. The ground set need not be small. -/
theorem compress {U : Finset (Finset ι)} (size : ∀ S ∈ U, #S ≤ q)
    (h : covers U s) : ∃ M ⊆ U, covers M s ∧ #M ≤ (q+s).choose q := by
  classical
  obtain ⟨M,mem,minimal⟩ := exists_min_image (U.powerset.filter fun V => covers V s)
    Finset.card ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h⟩⟩
  obtain ⟨ms,good⟩ := mem_filter.mp mem
  have sub := mem_powerset.mp ms
  have priv (S : Finset ι) (hs : S ∈ M) :
      ∃ Z : Finset ι, #Z ≤ s ∧ Disjoint S Z ∧ ∀ R ∈ M, R ≠ S → ∃ x ∈ R, x ∈ Z := by
    have bad : ¬ covers (M.erase S) s := by
      intro smaller
      have le := minimal (M.erase S) (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), smaller⟩)
      exact (card_erase_lt_of_mem hs).not_ge le
    unfold covers at bad
    push Not at bad
    obtain ⟨Z, hz, hit⟩ := bad
    obtain ⟨R, hr, clear⟩ := good Z hz
    have eq : R = S := by
      by_contra ne
      exact hit R (mem_erase.mpr ⟨ne,hr⟩) clear
    subst R
    exact ⟨Z,hz,clear,fun R hr ne => not_disjoint_iff.mp (hit R (mem_erase.mpr ⟨ne,hr⟩))⟩
  choose! Z small dis cross using priv
  exact ⟨M, sub, good, count_pairs univ M id Z q s
    (fun _ _ => ⟨subset_univ _,subset_univ _⟩) dis
    (fun _ a _ b ne => cross _ b _ a ne) (fun _ a => ⟨size _ (sub a), small _ a⟩)⟩

def formula (C : LinearCode F ι) (i : ι) (S : Finset ι) : Prop :=
  ∃ w : ι → F, ∀ x ∈ C, x i = ∑ j ∈ S, w j * x j

def avoids (C : LinearCode F ι) (q r : ℕ) : Prop :=
  ∀ (i : ι) (E : Finset ι), #E ≤ r → ∃ S : Finset ι, #S ≤ q ∧ Disjoint S E ∧ formula C i S

omit [DecidableEq ι] in
/-- Exact threshold from the hidden-coordinate proof in Lemma 6.1. -/
theorem need (a : IsCorrectableOnAverage q ρ ε (C : Set (ι → F)))
    (beat : BeatsGuessing F ε) (hr : (r : ℝ) ≤ ρ * Fintype.card ι) : avoids C q r := by
  intro i E small
  by_contra none
  apply (ThreeQueryLCC.Linear.lt_card_of_hidden a beat (i := i) (T := E) ?_).not_ge
    ((Nat.cast_le.mpr small).trans hr)
  intro S
  obtain ⟨w,hw⟩ | ⟨x,hx,hxi,hxs⟩ := ThreeQueryLCC.Linear.combination_or_hidden C i S
  · exact ⟨0,C.zero_mem,fun few away => False.elim (none ⟨S,few,away,w,hw⟩)⟩
  · exact ⟨x,hx,fun _ _ => ⟨hxi,hxs⟩⟩

theorem need_coins (a : IsLCCWithAnyCoins q ρ ε (C : Set (ι → F)))
    (beat : BeatsGuessing F ε) (hr : (r : ℝ) ≤ ρ * Fintype.card ι) : avoids C q r := by
  obtain ⟨_,larger,still⟩ := exists_between (lt_sub_comm.mp beat)
  exact need (a.onAverage larger) (lt_sub_comm.mp still) hr

def den (n q r : ℕ) : ℕ :=
  if r = 0 then 1 else if n ≤ r then 1 else
    let d := min q (n-r)
    (d + (r-1)).choose d + 1

omit [DecidableEq F] in
/-- Separate the target itself from a family avoiding it. -/
theorem menu (a : avoids C q r) (hq : 1 ≤ q) (hr : r ≤ Fintype.card ι) (i : ι) :
    ∃ M : Finset (Finset ι), covers M r ∧ #M ≤ den (Fintype.card ι) q r ∧
      ∀ S ∈ M, #S ≤ q ∧ formula C i S := by
  classical
  have direct : #{i} ≤ q ∧ formula C i {i} := by
    refine ⟨by simpa using hq, fun _ => 1, fun x _ => ?_⟩
    simp
  by_cases zero : r = 0
  · subst r
    refine ⟨{{i}},fun E he => ⟨{i},by simp,?_⟩,by simp [den],?_⟩
    · rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero he)]
      simp
    · simpa using direct
  by_cases allE : Fintype.card ι ≤ r
  · obtain ⟨S,hs,dis,form⟩ := a i univ (by simpa)
    refine ⟨{S},fun E _ => ⟨S,by simp,dis.mono_right (subset_univ _)⟩,?_,?_⟩
    · simp [den, zero, allE]
    · simpa using And.intro hs form
  let d := min q (Fintype.card ι-r)
  let U := (univ : Finset (Finset ι)).filter fun S => #S ≤ d ∧ i ∉ S ∧ formula C i S
  have good : covers U (r-1) := by
    intro Z hz
    have hi : #(insert i Z) ≤ r := by have := card_insert_le i Z; omega
    obtain ⟨E,inc,_,full⟩ := exists_subsuperset_card_eq (subset_univ _) hi
      (show r ≤ #(univ : Finset ι) by simpa)
    obtain ⟨S,small,away,form⟩ := a i E full.le
    have sub : S ⊆ univ \ E := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp away hx⟩
    have cap := card_le_card sub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, full] at cap
    exact ⟨S,mem_filter.mpr ⟨mem_univ _, le_min small cap, fun h =>
      disjoint_left.mp away h (inc (mem_insert_self _ _)),form⟩,
      away.mono_right ((subset_insert _ _).trans inc)⟩
  obtain ⟨M,sub,ok,small⟩ := compress (q := d)
    (fun _ h => (mem_filter.mp h).2.1) good
  refine ⟨insert {i} M,?_,?_,?_⟩
  · intro E he
    by_cases hi : i ∈ E
    · obtain ⟨S,hs,clear⟩ := ok (E.erase i) (by rw [card_erase_of_mem hi]; omega)
      refine ⟨S, mem_insert_of_mem hs, disjoint_left.mpr fun x hx hy => ?_⟩
      have miss : i ∉ S := (mem_filter.mp (sub hs)).2.2.1
      exact disjoint_left.mp clear hx (mem_erase.mpr ⟨fun eq => miss (eq ▸ hx),hy⟩)
    · exact ⟨{i},mem_insert_self _ _,by simpa⟩
  · rw [den,ite_eq_right zero,ite_eq_right allE]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right small 1)
  · intro S hs
    rcases mem_insert.mp hs with rfl|h
    · exact direct
    · obtain ⟨n,_,f⟩ := (mem_filter.mp (sub h)).2
      exact ⟨n.trans (min_le_left _ _),f⟩

omit [Fintype ι] [DecidableEq F] in
/-- Read exactly one copy of each position in a fixed linear formula. -/
theorem read_formula (S : Finset ι) (w : ι → F) :
    ∃ T : QueryAlg ι F F, T.AtMost #S ∧ ∀ y, T.run y = ∑ j ∈ S, w j * y j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.ret 0, QueryAlg.atMost_ret _, fun _ => by simp⟩
  | @insert j S h ih =>
    obtain ⟨T,small,out⟩ := ih
    refine ⟨.ask j (fun a => T.map (fun z => w j * a + z)),?_,?_⟩
    · rw [card_insert_of_notMem h]
      exact QueryAlg.atMost_ask_succ.mpr fun a => small.map _
    · intro y
      simp [out, sum_insert h]

theorem suffice (a : avoids C q r) (hq : 1 ≤ q) (hr : r ≤ Fintype.card ι)
    (radius : ρ * Fintype.card ι < (r : ℝ) + 1) :
    IsLCC q ρ (1 - 1 / (den (Fintype.card ι) q r : ℝ)) (C : Set (ι → F)) := by
  intro i
  classical
  obtain ⟨M,coversM,small,forms⟩ := menu a hq hr i
  obtain ⟨S,hs,_⟩ := coversM ∅ (by simp)
  have non : Nonempty M := ⟨⟨S,hs⟩⟩
  choose w correct using fun s : M => (forms s s.2).2
  choose T depth value using fun s : M => read_formula s.1 (w s)
  refine ⟨law T,?_,?_⟩
  · intro t ht
    obtain ⟨s,rfl⟩ := mem_support_law.mp ht
    exact (depth s).mono (forms s s.2).1
  · intro x hx y near
    let E := univ.filter (fun j => x j ≠ y j)
    have bound : #E ≤ r := by
      have h : (#E : ℝ) < (r : ℝ) + 1 := lt_of_le_of_lt near radius
      exact Nat.le_of_lt_succ (by exact_mod_cast h)
    obtain ⟨R,hR,clear⟩ := coversM E bound
    let s : M := ⟨R,hR⟩
    have ok : (T s).run y = x i := by
      rw [value, correct s x hx]
      exact sum_congr rfl fun j hj => congrArg (w s j * ·) (Eq.symm (by
        by_contra ne
        exact disjoint_left.mp clear hj (mem_filter.mpr ⟨mem_univ j,ne⟩)))
    rw [sub_sub_cancel,pr_law]
    have lower : (unif M).pr (· = s) ≤ (unif M).pr (fun t => (T t).run y = x i) :=
      Law.pr_mono _ fun t e => e.symm ▸ ok
    rw [pr_unif_eq, Fintype.card_coe] at lower
    exact (one_div_le_one_div_of_le (by exact_mod_cast card_pos.mpr ⟨S,hs⟩)
      (Nat.cast_le.mpr small)).trans lower

theorem infinite_iff [Infinite F] (hq : 1 ≤ q) (hr : r ≤ Fintype.card ι)
    (lo : (r : ℝ) ≤ ρ * Fintype.card ι) (hi : ρ * Fintype.card ι < (r : ℝ) + 1) :
    (∃ ε : ℝ, BeatsGuessing F ε ∧ IsLCCWithAnyCoins q ρ ε (C : Set (ι → F))) ↔
      IsLCC q ρ (1 - 1 / (den (Fintype.card ι) q r : ℝ)) (C : Set (ι → F)) := by
  constructor
  · rintro ⟨e,beat,h⟩
    exact suffice (need_coins h beat lo) hq hr hi
  · intro h
    have pos : 0 < den (Fintype.card ι) q r := by unfold den; split_ifs <;> simp
    refine ⟨_,?_,h.withAnyCoins⟩
    rw [BeatsGuessing,Nat.card_eq_zero_of_infinite,Nat.cast_zero,div_zero,sub_sub_cancel]
    positivity

theorem any_budget (bound : AnyFieldBound) : ∃ K : ℝ, ∀ (F : Type) [Field F]
    [DecidableEq F] [Infinite F] (n : ℕ) (ρ : ℝ) (C : LinearCode F (Fin n)),
    4 ≤ n → 0 < ρ → ρ ≤ 1 → avoids C 3 ⌊ρ * n⌋₊ →
      C.dim ≤ K / ρ * log₂ n ^ 3 * log₂ (log₂ n) := by
  obtain ⟨K,hK⟩ := bound
  refine ⟨K,?_⟩
  intro F _ _ _ n ρ C hn hp hu a
  have hr : ⌊ρ * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hi := Nat.lt_floor_add_one (ρ * n)
  have lo := Nat.floor_le (show 0 ≤ ρ * n by positivity)
  have law' := suffice (ρ := ρ) a (by decide) (by simpa using hr) (by simpa using hi)
  obtain ⟨e,b,g⟩ := (infinite_iff (ρ := ρ) (C := C) (q := 3) (r := ⌊ρ * n⌋₊)
    (by decide) (by simpa using hr) (by simpa using lo) (by simpa using hi)).mpr law'
  exact hK F n ρ e C hn hp hu b g

theorem finite_budget (bound : FiniteFieldBound) : ∃ K : ℝ, ∀ (F : Type) [Field F]
    [Fintype F] [DecidableEq F] (n : ℕ) (ρ : ℝ) (C : LinearCode F (Fin n)),
    2 ≤ n → 0 < ρ → ρ ≤ 1 → avoids C 3 ⌊ρ * n⌋₊ →
      den n 3 ⌊ρ * n⌋₊ < Fintype.card F →
      C.dim ≤ K * Fintype.card F / ρ * log₂ n ^ 2 := by
  obtain ⟨K,hK⟩ := bound
  refine ⟨K,?_⟩
  intro F _ _ _ n ρ C hn hp hu a many
  have hr : ⌊ρ * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hi := Nat.lt_floor_add_one (ρ * n)
  have law' := suffice (ρ := ρ) a (by decide) (by simpa using hr) (by simpa using hi)
  refine hK F n ρ _ C hn hp hu ?_ law'
  rw [BeatsGuessing,Nat.card_eq_fintype_card,sub_sub_cancel,Fintype.card_fin]
  have pos : 0 < den n 3 ⌊ρ * n⌋₊ := by unfold den; split_ifs <;> simp
  exact one_div_lt_one_div_of_lt (by exact_mod_cast pos) (by exact_mod_cast many)

#print axioms compress
#print axioms need
#print axioms need_coins
#print axioms menu
#print axioms read_formula
#print axioms suffice
#print axioms infinite_iff
#print axioms any_budget
#print axioms finite_budget
end Revisit205
