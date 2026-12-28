noncomputable section
namespace OrDegree
open Finset Filter Topology
variable {ι : Type} [Fintype ι]

/-- Probability mass on actual finite lifetime vectors. No final atom. -/
def geometric (x : ι → ℕ) : ℝ := ∏ i, θ ^ x i * (1 - θ)

theorem geometric_nonneg (x : ι → ℕ) : 0 ≤ geometric x :=
  prod_nonneg fun i _ => mul_nonneg (θ_pow_mem_Icc _).1 (sub_nonneg.mpr θ_mem_Icc.2)

theorem interior_mass {H : ℕ} {x : ι → ℕ} (hx : ∀ i, x i < H) :
    geometric x = ((lifetime H).iid ι).mass x := by
  rw [Law.iid, Law.mass_pi]
  refine prod_congr rfl fun i _ => ?_
  have split : (lifetime H).pr (x i ≤ ·) =
      (lifetime H).pr (· = x i) + (lifetime H).pr (x i + 1 ≤ ·) := by
    rw [← Law.pr_or_of_disjoint _ fun a => by omega]
    exact Law.pr_congr _ fun a => by omega
  rw [pr_le_lifetime, if_pos (hx i).le, pr_le_lifetime, if_pos (Nat.succ_le_of_lt (hx i)), pow_succ] at split
  unfold Law.mass
  linarith

/-- Every finite sum of the true expectation is controlled by a single
    finite experiment. Only interior atoms contribute on the left. -/
theorem finite_transfer {f : (ι → ℕ) → ℝ} (hf : ∀ x, 0 ≤ f x) {m : ℕ} {c : ℝ}
    (cap : ∀ H ≥ m, ((lifetime H).iid ι).ex f ≤ c) (s : Finset (ι → ℕ)) :
    ∑ x ∈ s, geometric x * f x ≤ c := by
  classical
  let H := m + s.sup (fun x => univ.sup x) + 1
  let ν := (lifetime H).iid ι
  have eq (x) (hx : x ∈ s) : geometric x = ν.mass x := by
    apply interior_mass
    intro i
    have a : x i ≤ univ.sup x := le_sup (mem_univ i)
    have b : univ.sup x ≤ s.sup (fun y => univ.sup y) := le_sup hx
    unfold H
    omega
  calc _ = ∑ x ∈ s, ν.mass x * f x := sum_congr rfl fun x hx => by rw [eq x hx]
       _ ≤ ∑ x ∈ s ∪ ν.support, ν.mass x * f x := sum_le_sum_of_subset_of_nonneg
           subset_union_left fun x _ _ => mul_nonneg (ν.mass_nonneg x) (hf x)
       _ = ν.ex f := (ν.ex_eq_sum_of_subset subset_union_right f).symm
       _ ≤ c := cap H (by unfold H; omega)

theorem geometric_sum : HasSum (geometric (ι := ι)) 1 := by
  classical
  have bound (s : Finset (ι → ℕ)) : ∑ x ∈ s, geometric x ≤ 1 := by
    simpa using finite_transfer (m := 0) (f := fun _ => (1 : ℝ)) (by simp) (c := 1) (by simp) s
  have sm := summable_of_sum_le (fun x => geometric_nonneg x) bound
  have eq : (∑' x : ι → ℕ, geometric x) = 1 := by
    refine le_antisymm (sm.tsum_le_of_sum_le bound) ?_
    have limit := (tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one θ_mem_Icc.1 (by norm_num [θ]))).pow (Fintype.card ι)
    rw [sub_zero,one_pow] at limit
    refine le_of_tendsto limit (Eventually.of_forall fun H => ?_)
    let ν := (lifetime H).iid ι
    have tail : 1 - θ ^ H = (lifetime H).pr (· < H) := by
      rw [show θ ^ H = (lifetime H).pr (H ≤ ·) by simp [pr_le_lifetime], ← Law.pr_not]
      exact Law.pr_congr _ fun a => not_le
    change (1 - θ ^ H) ^ Fintype.card ι ≤ _
    rw [tail, ← Law.pr_iid_forall, Law.pr_eq_sum_support]
    refine (sum_congr rfl (fun x hx => (interior_mass (mem_filter.mp hx).2).symm)).le.trans ?_
    exact sm.sum_le_tsum _ (fun x _ => geometric_nonneg x)
  exact eq ▸ sm.hasSum

end OrDegree
end
