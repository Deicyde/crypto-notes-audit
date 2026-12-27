import DelsarteLimit.Statements

/- Exact comparison of the finite paper LP with the upstream declarations. -/
open Finset Polynomial Real Filter Topology
namespace DelsarteLimit.FiniteReview

noncomputable section
abbrev VectorAt (N : ℕ) := Fin (N+1) → ℝ
variable {N : ℕ}

def extend (a : VectorAt N) (w : ℕ) : ℝ :=
  if h : w ≤ N then a ⟨w, Nat.lt_succ_of_le h⟩ else 0

def cut (N : ℕ) (A : ℕ → ℝ) : VectorAt N := fun w => A w.val

theorem agree (A : ℕ → ℝ) {w : ℕ} (h : w ≤ N) :
    extend (cut N A) w = A w := by
  simp [extend, h, cut]

def Allowed (δ : ℝ) (a : VectorAt N) : Prop :=
  extend a 0 = 1 ∧
  (∀ w ≤ N, 0 ≤ extend a w) ∧
  (∀ j ≤ N, 0 ≤ dual N (extend a) j) ∧
  ∀ w ≤ N, 0 < w → (w : ℝ) < δ * N → extend a w = 0

def attainable (N : ℕ) (δ : ℝ) : Set ℝ :=
  (fun a : VectorAt N => size N (extend a)) '' {a | Allowed δ a}

theorem size_cut (A : ℕ → ℝ) :
    size N (extend (cut N A)) = size N A := by
  unfold size
  refine Finset.sum_congr rfl fun w hw => agree A ?_
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)

theorem dual_cut (A : ℕ → ℝ) (j : ℕ) :
    dual N (extend (cut N A)) j = dual N A j := by
  unfold dual
  rw [size_cut]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [agree A (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw))]

theorem dual_tail (A : ℕ → ℝ) {j : ℕ} (hj : N < j) :
    dual N A j = 0 := by
  rw [dual, Finset.sum_eq_zero, zero_div]
  intro w hw
  have hw' : w ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  have hd : ((1 + X) ^ (N - w) * (1 - X) ^ w : ℝ[X]).natDegree ≤ N := by
    compute_degree
    omega
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj), mul_zero]

theorem exact_extension (δ : ℝ) (a : VectorAt N) :
    Allowed δ a ↔ Feasible N (extend a) ∧ HasDistance (extend a) (δ * N) := by
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    refine ⟨⟨h₀, ?_, ?_⟩, ?_⟩
    · intro w
      by_cases hw : w ≤ N
      · exact h₁ w hw
      · simp [extend, hw]
    · intro j
      by_cases hj : j ≤ N
      · exact h₂ j hj
      · rw [dual_tail _ (lt_of_not_ge hj)]
    · intro w hw hd
      by_cases hn : w ≤ N
      · exact h₃ w hn hw hd
      · simp [extend, hn]
  · rintro ⟨hf,hd⟩
    exact ⟨hf.zero, fun w _ => hf.nonneg w, fun j _ => hf.dual_nonneg j, fun w _ => hd w⟩

theorem exact_objectives (N : ℕ) (δ : ℝ) :
    attainable N δ = size N '' {A | Feasible N A ∧ HasDistance A (δ * N)} := by
  ext s
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨extend a, (exact_extension δ a).mp ha, rfl⟩
  · rintro ⟨A, ⟨hf, hd⟩, rfl⟩
    refine ⟨cut N A, ?_, size_cut A⟩
    change Allowed δ (cut N A)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [agree A (Nat.zero_le N), hf.zero]
    · intro w hw
      rw [agree A hw]
      exact hf.nonneg w
    · intro j _
      rw [dual_cut]
      exact hf.dual_nonneg j
    · intro w hn hw hd'
      rw [agree A hn]
      exact hd w hw hd'

theorem limit_iff :
    Limit ↔ ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun N : ℕ => logb 2 (sSup (attainable N δ)) / N) atTop (𝓝 (curve δ)) := by
  simp only [Limit, LP, exact_objectives]

theorem overestimate_iff :
    Overestimate ↔ ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ c > (0 : ℝ),
      ∀ᶠ N : ℕ in atTop, ∀ code : Finset (Fin N → Bool),
        Code.DistanceAtLeast (code : Set (Fin N → Bool)) (δ * N) →
        (2 : ℝ) ^ (c * N) * code.card ≤ sSup (attainable N δ) := by
  simp only [Overestimate, LP, exact_objectives]

#print axioms exact_objectives
#print axioms limit_iff
#print axioms overestimate_iff
end
end DelsarteLimit.FiniteReview
