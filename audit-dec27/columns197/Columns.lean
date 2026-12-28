import TwoSource.Definitions
import Shared.Probability.Extractors.UniformGiven

/-! Exact column criterion for the ordinary independent-source statements.
The two opening lemmas, locally renamed, use Shearer.lean lines 15–30
and FlatSources.lean lines 18–35 from the pin under the CC0 option. It uses only the elementary probability imports. -/

noncomputable section
/-- The `t` elements of largest weight. -/
theorem Finset.largest197 {ι : Type*} (s : Finset ι) (w : ι → ℝ) {t : ℕ} (h : t ≤ s.card) :
    ∃ S ⊆ s, S.card = t ∧ ∀ i ∈ S, ∀ j ∈ s, j ∉ S → w j ≤ w i := by
  classical
  induction t with
  | zero => exact ⟨∅, by simp⟩
  | succ t ih =>
    obtain ⟨S, sub, rfl, top⟩ := ih (by omega)
    obtain ⟨a, ha, best⟩ := (s \ S).exists_max_image w
      (Finset.sdiff_nonempty.2 fun le => by have := Finset.card_le_card le; omega)
    rw [Finset.mem_sdiff] at ha
    refine ⟨insert a S, Finset.insert_subset ha.1 sub, Finset.card_insert_of_notMem ha.2, fun i hi j hj out => ?_⟩
    have out' : j ∉ S := fun e => out (Finset.mem_insert_of_mem e)
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact best j (Finset.mem_sdiff.2 ⟨hj, out'⟩)
    · exact top i hi j hj out'

namespace Law
variable {α : Type*} (μ : Law α) {K : ℕ}

theorem top197 (pos : 0 < K) (h : ∀ a, μ.mass a ≤ 1 / K) (φ : α → ℝ) :
    ∃ (S : Finset α) (hS : S.Nonempty), S ⊆ μ.support ∧ S.card = K ∧ μ.ex φ ≤ (unifOn S hS).ex φ := by
  classical
  have large : K ≤ μ.support.card := by
    have := Finset.sum_le_card_nsmul μ.support μ.mass _ fun a _ => h a
    rwa [sum_support_mass, nsmul_eq_mul, mul_one_div, one_le_div (Nat.cast_pos.2 pos), Nat.cast_le] at this
  obtain ⟨S, sub, rfl, top⟩ := μ.support.largest197 φ large
  have hS := Finset.card_pos.1 pos
  obtain ⟨m, hm, least⟩ := S.exists_min_image φ hS
  refine ⟨S, hS, sub, rfl, ?_⟩
  suffices (μ.ex fun a => φ a - φ m) ≤ (unifOn S hS).ex fun a => φ a - φ m by
    simpa only [ex_sub, ex_const, sub_le_sub_iff_right] using this
  rw [μ.ex_eq_sum_support, (unifOn S hS).ex_eq_sum_of_subset (s := μ.support) (by rwa [support_unifOn])]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [mass_unifOn]
  split_ifs with mem
  · exact mul_le_mul_of_nonneg_right (h a) (sub_nonneg.2 (least a mem))
  · exact mul_le_mul_of_nonpos_right (μ.mass_nonneg a) (sub_nonpos.2 (top m hm a ha mem))

end Law
namespace Columns197
open TwoSource
variable {n n' m : ℕ}
variable (f : BitString n → BitString n' → BitString m) (X : Law (BitString n))

def error (y : BitString n') : ℝ := statDist (X.map fun x => f x y) (unif _)

def best (y : BitString n') (z : BitString m) : Prop :=
  (unif (BitString m)).mass z < (X.map fun x => f x y).mass z

theorem score (y : BitString n') (T : BitString m → Prop) :
    (X.ex fun x => testFunction T (f x y)) = (X.map fun x => f x y).pr T - (unif _).pr T := by
  classical
  simp only [testFunction, Law.ex_sub, Law.ex_const, Law.pr_eq, Law.ex_map]

theorem best_score (y : BitString n') :
    (X.ex fun x => testFunction (best f X y) (f x y)) = error f X y := by
  rw [score,error,statDist_eq_pr_sub_pr]
  rfl

theorem given_iff (Y : Law (BitString n')) (ε : ℝ) :
    (X.prod Y).UniformGiven (fun w => f w.1 w.2) Prod.snd ε ↔
      Y.ex (error f X) ≤ ε := by
  rw [Law.uniformGiven_iff]
  constructor
  · intro h
    have test := h (best f X)
    rw [Law.ex_prod'] at test
    exact (Y.ex_congr fun y => (best_score f X y).symm).trans_le test
  · intro h T
    rw [Law.ex_prod']
    refine le_trans (Y.ex_mono fun y => ?_) h
    exact (score f X y (T y)).trans_le
      (abs_le.1 (close_statDist (X.map fun x => f x y) (unif _) (T y))).2

theorem cap (r : ℕ) : (2 : ℝ) ^ (-(r : ℝ)) = 1 / ((2^r : ℕ) : ℝ) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  norm_cast

theorem flat_source {r : ℕ} {S : Finset (BitString n')} (hs : S.Nonempty)
    (card : S.card = 2^r) : (unifOn S hs).HasMinEntropy r := by
  classical
  intro a
  rw [mass_unifOn,card,cap]
  split_ifs
  · exact le_rfl
  · positivity

/-- The same statement allows every first source. The second source
can equivalently be uniform on any set of exactly 2^r points. -/
theorem criterion (k : ℝ) (r : ℕ) (ε : ℝ) :
    IsExtractor f k r ε ↔ ∀ A : Law (BitString n), A.HasMinEntropy k →
      ∀ S : Finset (BitString n'), ∀ hs : S.Nonempty, S.card = 2^r →
        (unifOn S hs).ex (error f A) ≤ ε := by
  constructor
  · intro h A ha S hs size
    exact (given_iff f A _ _).mp (h A _ ha (flat_source hs size))
  · intro h A B ha hb
    have upper : ∀ y, B.mass y ≤ 1 / ((2^r : ℕ) : ℝ) := fun y =>
      (hb y).trans_eq (cap r)
    obtain ⟨S,hs,_,size,bound⟩ := B.top197 (by positivity : 0 < (2^r : ℕ)) upper (error f A)
    exact (given_iff f A _ _).mpr (bound.trans (h A ha S hs size))

/-- Strictly fewer than 2^r columns can have distance greater than ε. -/
theorem most {k ε : ℝ} {r : ℕ} (h : IsExtractor f k r ε) (hx : X.HasMinEntropy k) :
    ∃ B : Finset (BitString n'), B.card < 2^r ∧
      ∀ y ∉ B, Close ε (X.map fun x => f x y) (unif _) := by
  classical
  let B := Finset.univ.filter fun y => ε < error f X y
  refine ⟨B, ?_, fun y hy => statDist_le_iff.mp (not_lt.mp fun gt =>
    hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, gt⟩))⟩
  by_contra! large
  obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq large
  have hs : S.Nonempty := Finset.card_pos.mp (by rw [card]; positivity)
  have bound := (criterion f k r ε).mp h X hx S hs card
  obtain ⟨y,mem,small⟩ := (unifOn S hs).exists_mem_le_ex (error f X)
  rw [support_unifOn] at mem
  exact (not_lt.mpr (small.trans bound)) (Finset.mem_filter.mp (sub mem)).2

#print axioms Law.top197
#print axioms score
#print axioms best_score
#print axioms given_iff
#print axioms cap
#print axioms flat_source
#print axioms criterion
#print axioms most
end Columns197
