import DepthHierarchy.Arithmetic.Standard
import DepthHierarchy.Arithmetic.Numbers
import Shared.Complexity.Boolean.DecisionTree

/-! Quantifier test for Note 173, Theorem 17.5.
The exponent must be chosen after the lower-level search problem.
The reduction below uses a constant input even though the formal
definition allows a decision tree to choose one. -/

noncomputable section
namespace DepthHierarchy.Arithmetic.Audit
open FirstOrder Language Complexity

/-- At least |b|^(s+1) oracle locations by iterating Buss's smash. -/
def address : ℕ → Term 2
  | 0 => &0
  | s+1 => (address s).smash (&0)

/-- Output a marked location in the range, or any location in the
range if none is marked. Both parts are sharply bounded. -/
def lookup (s : ℕ) : Formula 2 :=
  let t := (address s).len
  ∼((.rel .le ![&1, t] : Formula 2) ⟹
    ∼(allLE t ((.rel .oracle ![&2] : Formula 3) ⟹ (.rel .oracle ![&1] : Formula 3))))

theorem lookup_class (s i : ℕ) (p : Bool) : InClass i p (lookup s) := by
  refine .imp (.imp (.atomic ?_) (.imp (.sharp (address s) (.imp (.atomic ?_) (.atomic ?_))) .bot)) .bot
  all_goals constructor

theorem meaning {M : Type} [Numbers M] (α : M → Prop) (v : Fin 2 → M) (s : ℕ) :
    Sat α (lookup s) v ↔ v 1 ≤ len (eval v (address s)) ∧
      ∀ z ≤ len (eval v (address s)), α z → α (v 1) := by
  simp only [lookup, sat_not, sat_imp, sat_allLE, sat_le, sat_oracle,
    eval_len, not_imp, not_not]
  rfl

theorem lookup_total (s i : ℕ) : ProvesTotal i (lookup s) := by
  refine proves_of_sat fun M _ α _ v b none => ?_
  let L := len (eval ![b, (0:M)] (address s))
  have independent (t : ℕ) (y : M) : eval ![b,y] (address t) = eval ![b,0] (address t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change smash (eval ![b,y] (address t)) b = smash (eval ![b,0] (address t)) b
      rw [ih]
  have no (y : M) (hy : y ≤ L) (valid : ∀ z ≤ L, α z → α y) : False := by
    apply none y
    change Sat α (lookup s) (Fin.snoc (Fin.snoc v b) y)
    have env : Fin.snoc (Fin.snoc v b) y = ![b,y] := by
      funext j
      fin_cases j <;> rfl
    rw [env, meaning, independent]
    exact ⟨hy,valid⟩
  by_cases yes : ∃ z ≤ L, α z
  · obtain ⟨z, hz, hit⟩ := yes
    exact no z hz (fun _ _ _ => hit)
  · exact no 0 zero_le (fun z hz hit => False.elim (yes ⟨z,hz,hit⟩))

theorem address_lower (b y s : ℕ) :
    b.size ^ (s+1) ≤ (eval ![b,y] (address s)).size := by
  induction s with
  | zero => rw [pow_one]; exact le_rfl
  | succ s ih =>
    change b.size ^ (s+1+1) ≤ Nat.size (2 ^ ((eval ![b,y] (address s)).size * b.size))
    rw [Nat.size_pow, pow_succ _ (s+1)]
    exact Nat.le_succ_of_le (Nat.mul_le_mul_right _ ih)

variable {P : Formula 2} {i : ℕ}

/-- A fixed target input of k bits works for every a up to k^r. -/
theorem short_blocks (easy : EasyToCheck P) (total : ProvesTotal i P) (r : ℕ) :
    ∃ s c : ℕ, ∀ k : ℕ, 3 ≤ k → c ≤ k → ∀ a ≤ k^r,
      ∃ R : Reduction P a (lookup s) k, ∀ α, R.input α = 2^(k-1) := by
  classical
  obtain ⟨c, he⟩ := easy
  let s := (r+1)*c
  refine ⟨s,c,fun k hk ck a ha => ?_⟩
  let b := 2^(k-1)
  have size : b.size = k := by dsimp [b]; rw [Nat.size_pow]; omega
  let bit := fun v (α : ℕ → Bool) => decide (Holds (fun x => α x) P ![a, v])
  have cheap (v : ℕ) : HasDecisionTree (bit v) k := by
    let f := fun p : Prop => decide p
    exact ((he a v).2.map f).mono ck
  refine ⟨⟨fun _ => b, bit, fun y _ => y, fun _ => size.le, .const _, cheap,
    fun _ => .const _, ?_⟩, fun _ => rfl⟩
  intro α y valid
  have sol : ∃ z, Holds (fun x => α x) P ![a,z] := by
    let := standard fun x => α x
    have := standard_model i (fun x => α x)
    exact total.exists_solution a
  obtain ⟨z, hz⟩ := sol
  have room : z ≤ (eval ![b,y] (address s)).size := by
    have step : a + 2 ≤ k^(r+1) := by
      have pos : 0 < k^r := pow_pos (by omega) _
      rw [pow_succ]
      nlinarith
    apply le_trans ((he a z).1 _ hz)
    apply le_trans (Nat.pow_le_pow_left step c)
    rw [← pow_mul]
    apply le_trans _ (address_lower b y s)
    rw [size]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ s)
  have marked := ((meaning _ _ _).mp (holds_iff_sat.mp valid)).2 z room (decide_eq_true hz)
  change bit y α = true at marked
  exact of_decide_eq_true marked

/-- A common positive exponent fails even if only the threshold is
allowed to depend on the target and the source problem. -/
theorem no_common_exponent (easy : EasyToCheck P) (total : ProvesTotal i P)
    (j : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ Q, IsSigma 1 Q ∧ ProvesTotal j Q ∧
      ∀ N : ℕ, ∃ a k : ℕ, N ≤ a ∧ (k : ℝ) < (a : ℝ)^ε ∧
        ∃ R : Reduction P a Q k, ∀ α, R.input α = 2^(k-1) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have big : 1 < (r : ℝ)*ε := (div_lt_iff₀ pos).mp hr
  have rp : 0 < r := by
    by_contra! h
    have : r = 0 := by omega
    simp [this] at big
    norm_num at big
  obtain ⟨s,c,ok⟩ := short_blocks easy total r
  refine ⟨lookup s, lookup_class _ _ _, lookup_total _ _, fun N => ?_⟩
  let k := N+c+3
  have hk : 3 ≤ k := by dsimp [k]; omega
  refine ⟨k^r,k,le_trans (by dsimp [k]; omega : N ≤ k) (Nat.le_self_pow (by omega) _), ?_,
    ok k hk (by dsimp [k]; omega) _ le_rfl⟩
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
  simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
    (show 1 < (k : ℝ) by exact_mod_cast (show 1 < k by omega)) big

#print axioms lookup_class
#print axioms meaning
#print axioms lookup_total
#print axioms address_lower
#print axioms short_blocks
#print axioms no_common_exponent
end DepthHierarchy.Arithmetic.Audit
end
