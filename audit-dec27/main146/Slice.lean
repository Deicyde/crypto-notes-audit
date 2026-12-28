import ThresholdCircuits.Statements
import Shared.Probability.Uniform

/- The restriction in the paper's proof of Theorem 1.1, using the first
coordinate of each input. The remaining n coordinates keep their order. -/
noncomputable section
namespace Slice146
open ThresholdCircuits Finset Real

abbrev I (n : ℕ) := Fin n ⊕ Fin n
abbrev Ckt (n : ℕ) := DepthTwoCircuit (I n)
variable {n : ℕ}

def push (b : Bool) (x : Bits n) : Bits (n+1) := Fin.cons b x

def score {ι : Type} [Fintype ι] (w : ι → ℝ) (z : ι → Bool) : ℝ :=
  ∑ i, if z i then w i else 0

theorem fires {ι : Type} [Fintype ι] (g : ThresholdGate ι) (z : ι → Bool) :
    g.eval z = true ↔ g.threshold ≤ score g.weight z := by
  simp only [ThresholdGate.eval, score, decide_eq_true_eq]

/-- Negate a threshold gate without interpreting a tie as both Boolean answers.
    If there is a losing score, use the greatest such score as the new cutoff. -/
theorem opposite {ι : Type} [Fintype ι] (g : ThresholdGate ι) :
    ∃ g' : ThresholdGate ι, ∀ z, g'.eval z = !(g.eval z) := by
  classical
  let losers := univ.filter fun z => score g.weight z < g.threshold
  have mem (z) : z ∈ losers ↔ score g.weight z < g.threshold := by simp [losers]
  by_cases h : losers.Nonempty
  · obtain ⟨z, hz, top⟩ := exists_max_image losers (score g.weight) h
    refine ⟨⟨fun i => -g.weight i, -score g.weight z⟩, fun x => ?_⟩
    have neg : score (fun i => -g.weight i) x = -score g.weight x := by
      unfold score
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      split <;> simp
    have cut : score g.weight x ≤ score g.weight z ↔ score g.weight x < g.threshold :=
      ⟨fun le => le.trans_lt ((mem z).mp hz), fun lt => top x ((mem x).mpr lt)⟩
    apply Bool.eq_iff_iff.mpr
    have inv (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
    rw [fires, inv, fires]
    change -score g.weight z ≤ score (fun i => -g.weight i) x ↔ _
    rw [neg, neg_le_neg_iff, cut, not_le]
  · refine ⟨⟨fun _ => 0, 1⟩, fun x => ?_⟩
    have hx : g.eval x = true := (fires _ _).mpr
      (le_of_not_gt fun lt => h ⟨x, (mem x).mpr lt⟩)
    rw [hx]
    simp [ThresholdGate.eval]

def fixed (w : I (n+1) → ℝ) (a b : Bool) : ℝ :=
  (if a then w (.inl 0) else 0) + (if b then w (.inr 0) else 0)

def skip (i : I n) : I (n+1) := Sum.map Fin.succ Fin.succ i

theorem split_score (w : I (n+1) → ℝ) (a b : Bool) (x y : Bits n) :
    score w (Sum.elim (push a x) (push b y)) =
      fixed w a b + score (fun i => w (skip i)) (Sum.elim x y) := by
  unfold score
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [push, Fin.cons_zero, Fin.cons_succ, Sum.elim_inl, Sum.elim_inr, fixed, skip,
    Sum.map_inl, Sum.map_inr]
  exact add_add_add_comm _ _ _ _

theorem pair_score {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι ⊕ κ → ℝ) (x : ι → Bool) (y : κ → Bool) :
    score w (Sum.elim x y) =
      score (fun i => w (.inl i)) x + score (fun j => w (.inr j)) y := by
  unfold score
  rw [Fintype.sum_sum_type]
  rfl

def restrict (C : Ckt (n+1)) (a b : Bool) : Ckt n where
  width := C.width
  bottom j := ⟨fun i => (C.bottom j).weight (skip i),
    (C.bottom j).threshold - fixed (C.bottom j).weight a b⟩
  output := ⟨fun i => C.output.weight (Sum.map skip id i),
    C.output.threshold - fixed (fun i => C.output.weight (.inl i)) a b⟩

theorem eval_restrict (C : Ckt (n+1)) (a b : Bool) (x y : Bits n) :
    (restrict C a b).eval (Sum.elim x y) =
      C.eval (Sum.elim (push a x) (push b y)) := by
  let z := Sum.elim (push a x) (push b y)
  have bottom (j : Fin C.width) :
      ((restrict C a b).bottom j).eval (Sum.elim x y) = (C.bottom j).eval z := by
    apply Bool.eq_iff_iff.mpr
    rw [fires, fires, show z = _ from rfl, split_score]
    exact sub_le_iff_le_add'.trans Iff.rfl
  let u := fun j => (C.bottom j).eval z
  have split : score C.output.weight (Sum.elim z u) =
      fixed (fun i => C.output.weight (.inl i)) a b +
      score (fun i => C.output.weight (Sum.map skip id i)) (Sum.elim (Sum.elim x y) u) := by
    rw [pair_score _ z u, pair_score _ (Sum.elim x y) u]
    have eq := split_score (fun i => C.output.weight (.inl i)) a b x y
    exact (congrArg (· + score (fun i => C.output.weight (.inr i)) u) eq).trans
      (add_assoc _ _ _)
  unfold DepthTwoCircuit.eval
  refine (congrArg (fun v : Fin C.width → Bool => (restrict C a b).output.eval
    (Sum.elim (Sum.elim x y) v)) (funext bottom)).trans ?_
  apply Bool.eq_iff_iff.mpr
  rw [fires, fires]
  exact sub_le_iff_le_add'.trans (iff_of_eq (congrArg (C.output.threshold ≤ ·) split.symm))

theorem product_push (a b : Bool) (x y : Bits n) :
    innerProduct (push a x) (push b y) =
      if a && b then !(innerProduct x y) else innerProduct x y := by
  have bit (c : Bool) : (if c = true then (1 : ℕ) else 0) = c.toNat := by cases c <;> rfl
  have count {k : ℕ} (s t : Bits k) :
      innerProduct s t = decide ((∑ i, (s i && t i).toNat) % 2 = 1) := by
    simp only [innerProduct, Finset.card_filter, bit]
  rw [count, count, Fin.sum_univ_succ]
  have flip (d : Bool) (k : ℕ) :
      decide ((d.toNat + k) % 2 = 1) = if d then !decide (k % 2 = 1) else decide (k % 2 = 1) := by
    cases d with
    | false => simp
    | true =>
      change decide ((1+k) % 2 = 1) = !decide (k % 2 = 1)
      by_cases hk : k % 2 = 1
      · rw [decide_eq_true hk, decide_eq_false (by omega : ¬ (1+k) % 2 = 1)]
        rfl
      · rw [decide_eq_false hk, decide_eq_true (by omega : (1+k) % 2 = 1)]
        rfl
  simp only [push, Fin.cons_zero, Fin.cons_succ, flip]


def acc (C : Ckt n) : ℝ := fraction fun x y => C.eval (Sum.elim x y) = innerProduct x y

def part (C : Ckt (n+1)) (a b : Bool) : ℝ :=
  fraction fun x y => C.eval (Sum.elim (push a x) (push b y)) =
    innerProduct (push a x) (push b y)

theorem realize (C : Ckt (n+1)) (a b : Bool) :
    ∃ D : Ckt n, D.size = C.size ∧ acc D = part C a b := by
  let R := restrict C a b
  by_cases h : (a && b) = true
  · obtain ⟨g, hg⟩ := opposite R.output
    let D : Ckt n := { R with output := g }
    have hd (x y : Bits n) : D.eval (Sum.elim x y) = !(R.eval (Sum.elim x y)) :=
      hg _
    refine ⟨D, rfl, ?_⟩
    unfold acc part
    simp_rw [hd, show R = restrict C a b from rfl, eval_restrict, product_push, h, ite_true]
    congr 1
    funext x y
    apply propext
    cases C.eval (Sum.elim (push a x) (push b y)) <;> cases innerProduct x y <;> decide
  · refine ⟨R, rfl, ?_⟩
    unfold acc part R
    simp [eval_restrict, product_push, h]

def splitPairs (n : ℕ) : ((Bool × Bool) × Bits n × Bits n) ≃ (Bits (n+1) × Bits (n+1)) where
  toFun p := (push p.1.1 p.2.1, push p.1.2 p.2.2)
  invFun p := ((p.1 0, p.2 0), Fin.tail p.1, Fin.tail p.2)
  left_inv := by
    rintro ⟨⟨a,b⟩,x,y⟩
    simp [push]
  right_inv := by
    rintro ⟨x,y⟩
    simp only [push, Fin.cons_self_tail]

theorem average (C : Ckt (n+1)) :
    acc C = (part C true true + part C true false +
      (part C false true + part C false false))/4 := by
  unfold acc fraction
  rw [← pr_unif_equiv (splitPairs n), pr_unif_prod, ex_unif, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool]
  norm_num
  rfl

theorem reduce (C : Ckt (n+1)) : ∃ D : Ckt n, D.size = C.size ∧ acc C ≤ acc D := by
  obtain ⟨a,b,h⟩ : ∃ a b, acc C ≤ part C a b := by
    by_contra! small
    linarith [average C, small true true, small true false, small false true, small false false]
  obtain ⟨D, same, eq⟩ := realize C a b
  exact ⟨D, same, eq.symm ▸ h⟩

def price (s k : ℕ) (α : ℝ) : ℝ :=
  α⁻¹ ^ 6 * logb 2 (2 / α) * logb 2 (2 * (s : ℝ) * k) ^ 2 * logb 2 (2 * (s : ℝ) * k / α)

def EvenCase : Prop :=
  ∃ c > (0 : ℝ), ∀ k ≥ 1, Even k → ∀ α > (0 : ℝ), ∀ C : Ckt k,
    1 / 2 + α ≤ acc C → c * (k : ℝ) ^ (1 / 4 : ℝ) ≤ price C.size k α

theorem budget {α : ℝ} {s k l : ℕ} (pos : 0 < α) (le : α ≤ 1)
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hl : k ≤ l) :
    1 ≤ price s k α ∧ price s k α ≤ price s l α := by
  let A := 2 * (s : ℝ) * k
  let B := 2 * (s : ℝ) * l
  have two : 2 ≤ A := by
    have : 1 ≤ s * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hs hk).ne'
    dsimp [A]
    exact_mod_cast (show 2 ≤ 2*s*k by rw [mul_assoc]; omega)
  have AB : A ≤ B := by unfold A B; gcongr
  have ge (u : ℝ) (hu : 2 ≤ u) : 1 ≤ logb 2 u :=
    (logb_self_eq_one one_lt_two).symm.le.trans (logb_le_logb_of_le one_lt_two two_pos hu)
  have inv := one_le_pow₀ (n := 6) ((one_le_inv₀ pos).mpr le)
  have h1 := ge _ (le_div_self zero_le_two pos le)
  have h2 := ge A two
  have h3 := ge _ (two.trans (le_div_self (by linarith) pos le))
  have h4 := logb_le_logb_of_le one_lt_two (by linarith : 0 < A) AB
  have h5 := logb_le_logb_of_le one_lt_two (div_pos (by linarith : 0 < A) pos)
    (div_le_div_of_nonneg_right AB pos.le)
  have c := one_le_mul_of_one_le_of_one_le inv h1
  have d := one_le_mul_of_one_le_of_one_le c (one_le_pow₀ (n := 2) h2)
  refine ⟨one_le_mul_of_one_le_of_one_le d h3, ?_⟩
  have non : 0 ≤ logb 2 A := zero_le_one.trans h2
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ non h4 2)
    (zero_le_one.trans c)) h5 (zero_le_one.trans h3)
    (mul_nonneg (zero_le_one.trans c) (sq_nonneg _))

theorem pick (C : Ckt n) (hn : 1 ≤ n) (one : n ≠ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ Even k ∧ k ≤ n ∧ n ≤ 2*k ∧ n ≤ k + 1 ∧
        ∃ D : Ckt k, D.size = C.size ∧ acc C ≤ acc D := by
    by_cases he : Even n
    · exact ⟨n, hn, he, le_rfl, by omega, by omega, C, rfl, le_rfl⟩
    cases n with
    | zero => omega
    | succ k =>
      have even : Even k := by rw [Nat.even_iff]; rw [Nat.not_even_iff] at he; omega
      exact ⟨k, by omega, even, by omega, by omega, by omega, reduce C⟩

theorem all_lengths (h : EvenCase) : CircuitTradeoff := by
  obtain ⟨c, hc, bound⟩ := h
  let d := min 1 (c / 2)
  have hd : 0 < d := lt_min one_pos (half_pos hc)
  have half : d * 2 ≤ c := by have : d ≤ c / 2 := min_le_right _ _; linarith
  refine ⟨d, hd, fun n hn α hα C good => ?_⟩
  have ha : α ≤ 1 := by
    have hmax : acc C ≤ 1 := Law.pr_le_one _ _
    change 1 / 2 + α ≤ acc C at good
    linarith
  have hs : 1 ≤ C.size := Nat.succ_pos C.width
  change d * (n : ℝ) ^ (1 / 4 : ℝ) ≤ price C.size n α
  by_cases one : n = 1
  · subst n
    rw [Nat.cast_one, Real.one_rpow, mul_one]
    exact (min_le_left _ _).trans (budget hα ha hs le_rfl le_rfl).1
  obtain ⟨k, hk, ev, small, big, _, D, same, win⟩ := pick C hn one
  have root := bound k hk ev α hα D (good.trans win)
  rw [same] at root
  have exp : (n : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 4 : ℝ) := by
    have xy : (n : ℝ) ≤ 2 * k := by exact_mod_cast big
    refine (Real.rpow_le_rpow (Nat.cast_nonneg n) xy (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg k)]
    have pow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1:ℝ)/4 ≤ 1)).trans
        (Real.rpow_one _).le
    exact mul_le_mul_of_nonneg_right pow (by positivity)
  calc
    _ ≤ d * (2 * (k : ℝ) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left exp hd.le
    _ ≤ c * (k : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right half (by positivity)
    _ ≤ _ := root.trans (budget hα ha hs hk small).2

theorem equivalent : CircuitTradeoff ↔ EvenCase := by
  refine ⟨?_, all_lengths⟩
  rintro ⟨c,hc,h⟩
  exact ⟨c,hc, fun n hn _ => h n hn⟩

open Filter

def EvenHard : Prop :=
  ∀ α > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n → ∀ C : Ckt n,
    1 / 2 + α ≤ acc C → (2 : ℝ) ^ (c * (n : ℝ) ^ (1 / 12 : ℝ)) ≤ C.size

theorem fixed_advantage : InnerProductIsHard ↔ EvenHard := by
  constructor
  · intro h α hα
    obtain ⟨c,hc,large⟩ := h α hα
    refine ⟨c,hc,?_⟩
    filter_upwards [large] with n estimate
    exact fun _ => estimate
  intro h α hα
  obtain ⟨c,hc,large⟩ := h α hα
  obtain ⟨t,ht⟩ := eventually_atTop.mp large
  refine ⟨c/2, half_pos hc, eventually_atTop.mpr ⟨t+2, ?_⟩⟩
  intro n hn C good
  obtain ⟨k, _, ev, _, big, near, D, same, win⟩ := pick C (by omega) (by omega)
  have root := ht k (by omega) ev D (good.trans win)
  rw [same] at root
  refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) root
  have xy : (n : ℝ) ≤ 2 * k := by exact_mod_cast big
  have exp := Real.rpow_le_rpow (Nat.cast_nonneg n) xy (by norm_num : (0:ℝ) ≤ 1/12)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg k)] at exp
  have pow : (2 : ℝ) ^ (1 / 12 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1:ℝ)/12 ≤ 1)).trans
      (Real.rpow_one _).le
  have step := mul_le_mul_of_nonneg_left (exp.trans
    (mul_le_mul_of_nonneg_right pow (by positivity))) hc.le
  linarith only [step]

end Slice146

#print axioms Slice146.opposite
#print axioms Slice146.eval_restrict
#print axioms Slice146.product_push
#print axioms Slice146.realize
#print axioms Slice146.average
#print axioms Slice146.reduce
#print axioms Slice146.budget
#print axioms Slice146.all_lengths
#print axioms Slice146.equivalent
#print axioms Slice146.fixed_advantage
