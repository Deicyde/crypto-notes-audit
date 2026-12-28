import OrDegree.Statements
import Shared.Probability.Expectation
import Shared.Algebra.MvPolynomial.Basic
import Pair

/-! The exact threshold on the upstream real-polynomial definition. -/
namespace Affine209.Cube
open Finset MvPolynomial OrDegree
noncomputable section
abbrev A := Fin 5
abbrev V := Option A
abbrev Poly := MvPolynomial A ℝ

def threshold (x : A → Bool) : Bool := decide (#{i | x i = true} ≤ 2)
def pt (i j : V) (b : Bool) (k : A) := if i = some k ∨ j = some k then !b else b

theorem labels : ∀ i j : V, i ≠ j →
    threshold (pt i j false) = true ∧ threshold (pt i j true) = false := by decide +kernel

theorem all_variables : DependsOnAll threshold := by
  intro i
  let x (k : A) := decide (k = i + 1 ∨ k = i + 2)
  refine ⟨x, ?_⟩
  unfold x
  fin_cases i <;> decide +kernel

def c (p : Poly) := p.coeff 0
def a (p : Poly) (i : A) := p.coeff (Finsupp.single i 1)
def slope (p : Poly) : V → ℝ
  | none => 0
  | some i => a p i

theorem affine (p : Poly) (hp : p.totalDegree ≤ 1) (x : A → ℝ) :
    eval x p = c p + ∑ i, a p i * x i := by
  let e (i : A) := Finsupp.single i (1 : ℕ)
  have ei : Function.Injective e := Finsupp.single_left_injective one_ne_zero
  have ne : (0 : A →₀ ℕ) ∉ univ.image e := by simp [e]
  have sub : p.support ⊆ insert 0 (univ.image e) := by
    intro m hm
    have h := totalDegree_le_iff.mp hp m hm
    rcases Nat.eq_zero_or_pos (m.sum fun _ v => v) with h0|h0
    · refine mem_insert.mpr (.inl ?_)
      ext i
      by_cases hi : i ∈ m.support
      · exact Nat.eq_zero_of_le_zero (h0 ▸ (show m i ≤ m.sum (fun _ n => n) from
          single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi))
      · exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)
    obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff m).mp (le_antisymm h h0)
    exact mem_insert.mpr (.inr (mem_image_of_mem e (mem_univ i)))
  rw [eval_eq, sum_subset sub (by
    intro m _ hm
    rw [notMem_support_iff.mp hm, zero_mul]), sum_insert ne, sum_image ei.injOn]
  simp [c,a,e]

def z (p : Poly) (i : V) := slope p i + (c p - 1)/2
def delta (p : Poly) := 2*c p + (∑ k, a p k) - 1

theorem residual (p : Poly) (hp : p.totalDegree ≤ 1) (i j : V) (h : i ≠ j) :
    eval (cubePoint (pt i j false)) p - 1 = z p i + z p j ∧
    eval (cubePoint (pt i j true)) p = delta p - (z p i + z p j) := by
  have add (r : V) : (∑ k, if r = some k then a p k else 0) = slope p r := by
    cases r <;> simp [slope]
  have left (k : A) : a p k * cubePoint (pt i j false) k =
      (if i = some k then a p k else 0) + (if j = some k then a p k else 0) := by
    by_cases hi : i = some k
    · simp [cubePoint,pt,hi, show j ≠ some k by exact hi ▸ Ne.symm h]
    · by_cases hj : j = some k <;> simp [cubePoint,pt,hi,hj]
  have right (k : A) : a p k * cubePoint (pt i j true) k =
      a p k - a p k * cubePoint (pt i j false) k := by
    by_cases e : i = some k ∨ j = some k <;> simp [cubePoint,pt,e]
  rw [affine p hp, affine p hp]
  simp only [right, left, sum_sub_distrib, sum_add_distrib, add, delta, z]
  constructor <;> ring

theorem point_bound (p : Poly) :
    tally (z p) (delta p) ≤ 40 ∧
      (tally (z p) (delta p) = 40 → delta p = 0 ∧ ∃! i, z p i ≠ 0) := by
  refine sharp (by simp [V,A]) _ _ fun h => ?_
  by_contra! bad
  have h₀ := bad none
  simp only [z,slope] at h₀
  have ha (k : A) : a p k = 0 := by
    have hk := bad (some k)
    simp only [z,slope] at hk
    linarith
  simp only [delta,ha,sum_const_zero] at h
  linarith

def score (p : Poly) : ℝ := tally (z p) (delta p)

theorem mean (μ : Law Poly) (ε : ℝ) (h : IsProbabilisticPolynomial μ ε threshold 1) :
    60*(1-ε) ≤ μ.ex score := by
  have each (i j : V) : (if i = j then 0 else 2 * (1-ε)) ≤
      μ.ex (fun p => (pair (z p) (delta p) i j : ℝ)) := by
    by_cases e : i = j
    · simp [pair,e]
    obtain ⟨u,v⟩ := labels i j e
    have lo := h.correct (pt i j false)
    have hi := h.correct (pt i j true)
    rw [u, Law.pr_eq] at lo
    rw [v, Law.pr_eq] at hi
    rw [ite_eq_right e, two_mul]
    refine (add_le_add lo hi).trans_eq ?_
    rw [← Law.ex_add]
    apply μ.ex_congr_support
    intro p hp
    obtain ⟨h₁,h₂⟩ := residual p (h.degree_le p hp) i j e
    have e₁ : eval (cubePoint (pt i j false)) p = 1 ↔ z p i + z p j = 0 := by
      rw [← h₁, sub_eq_zero]
    have e₂ : eval (cubePoint (pt i j true)) p = 0 ↔ z p i + z p j - delta p = 0 := by
      rw [h₂, sub_eq_zero, sub_eq_zero, eq_comm]
    simp [pair, e, bit, Z, e₁, e₂]
  have total := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => each i j
  have val (i : V) : (∑ j : V, if i = j then (0:ℝ) else 2 * (1-ε)) = 5*(2*(1-ε)) := by
    have hx (j : V) : (if i = j then (0:ℝ) else 2*(1-ε)) =
        2*(1-ε) - (if j = i then 2*(1-ε) else 0) := by
      by_cases he : i = j
      · subst j; simp
      · simp [he, Ne.symm he]
    simp_rw [hx]
    rw [sum_sub_distrib]
    simp [V,A]
    ring
  simp only [val, sum_const, card_univ, nsmul_eq_mul] at total
  have card : Fintype.card V = 6 := by simp [V,A]
  rw [card] at total
  change 60*(1-ε) ≤ μ.ex fun p => ((tally (z p) (delta p)):ℝ)
  simp only [tally, Int.cast_sum, Law.ex_sum]
  push_cast at total
  linarith

theorem necessary (μ : Law Poly) (ε : ℝ) (h : IsProbabilisticPolynomial μ ε threshold 1) :
    1/3 ≤ ε := by
  have best : μ.ex score ≤ 40 :=
    μ.ex_le_const fun p => by unfold score; exact_mod_cast (point_bound p).1
  linarith [mean μ ε h]

theorem equality (μ : Law Poly) (h : IsProbabilisticPolynomial μ (1/3) threshold 1)
    (p : Poly) (hp : p ∈ μ.support) : delta p = 0 ∧ ∃! i, z p i ≠ 0 := by
  have bd (P : Poly) : score P ≤ 40 := by unfold score; exact_mod_cast (point_bound P).1
  have e : (μ.ex fun P => 40 - score P) = 0 := by
    rw [Law.ex_sub, Law.ex_const]
    linarith [mean μ (1/3) h, μ.ex_le_const bd]
  have h₀ := (μ.ex_eq_zero_iff (fun P => sub_nonneg.mpr (bd P))).mp e p hp
  refine (point_bound p).2 ?_
  have eq : score p = 40 := (sub_eq_zero.mp h₀).symm
  unfold score at eq
  exact_mod_cast eq

def hit (i : V) (p : Poly) : ℝ := if z p i = 0 then 0 else 1

theorem masses (μ : Law Poly) (h : IsProbabilisticPolynomial μ (1/3) threshold 1) :
    ∀ i, μ.ex (hit i) = 1/6 := by
  have total : ∑ i, μ.ex (hit i) = 1 := by
    rw [← Law.ex_sum, ← μ.ex_const 1]
    apply μ.ex_congr_support
    intro p hp
    obtain ⟨i,hi,unique⟩ := (equality μ h p hp).2
    rw [sum_eq_single i]
    · simp [hit,hi]
    · intro j _ hj
      simp [hit, show z p j = 0 from Classical.byContradiction fun hn => hj (unique j hn)]
    · simp
  have cap (i j : V) (e : i ≠ j) : μ.ex (hit i) + μ.ex (hit j) ≤ 1/3 := by
    have lo := h.correct (pt i j false)
    rw [(labels i j e).1, Law.pr_eq] at lo
    have value : (μ.ex fun p => if eval (cubePoint (pt i j false)) p = bit true then 1 else 0) =
        μ.ex fun p => 1 - (hit i p + hit j p) := by
      apply μ.ex_congr_support
      intro p hp
      obtain ⟨k,_,unique⟩ := (equality μ h p hp).2
      have res := (residual p (h.degree_le p hp) i j e).1
      have test : eval (cubePoint (pt i j false)) p = bit true ↔ z p i + z p j = 0 := by
        change _ = (1:ℝ) ↔ _
        rw [← res, sub_eq_zero]
      by_cases hi : z p i = 0
      · by_cases hj : z p j = 0 <;> simp [hit,test,hi,hj]
      · have hj : z p j = 0 := Classical.byContradiction fun hn => e ((unique i hi).trans (unique j hn).symm)
        simp [hit,test,hi,hj]
    rw [value, Law.ex_sub, Law.ex_const, Law.ex_add] at lo
    linarith
  have each (i : V) : μ.ex (hit i) ≤ 1/6 := by
    have b (j : V) : μ.ex (hit i) + μ.ex (hit j) ≤
        1/3 + if j = i then 2*μ.ex (hit i) - 1/3 else 0 := by
      by_cases he : j = i
      · subst j; simp; linarith
      · simpa [he] using cap i j (Ne.symm he)
    have tot := sum_le_sum (s := univ) fun j _ => b j
    rw [sum_add_distrib, total, sum_add_distrib, sum_ite_eq'] at tot
    simp [V,A] at tot
    linarith
  have same : (∑ i, μ.ex (hit i)) = ∑ _ : V, (1:ℝ)/6 := by
    rw [total]
    simp [V,A]
  exact fun i => (sum_eq_sum_iff_of_le (fun j _ => each j)).mp same i (mem_univ i)

theorem bounded_coins_impossible (μ : Law Poly)
    (h : IsProbabilisticPolynomial μ (1/3) threshold 1) (r : ℕ) (i : V) :
    ¬ ∃ m : ℕ, (m:ℝ) = (2:ℝ)^r * μ.ex (hit i) := by
  rintro ⟨m,hm⟩
  rw [masses μ h i] at hm
  have e : 2^r = 3*(2*m) := by
    exact_mod_cast (show (2:ℝ)^r = 3*(2*(m:ℝ)) from by linarith)
  have dvd : 3 ∣ 2^r := ⟨_,e⟩
  exact (by decide : ¬(3:ℕ) ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow dvd)

#print axioms masses
#print axioms bounded_coins_impossible

#print axioms labels
#print axioms all_variables
#print axioms affine
#print axioms residual
#print axioms point_bound
#print axioms mean
#print axioms necessary
#print axioms equality
end
end Affine209.Cube
