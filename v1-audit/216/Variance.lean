import Pair
import Signs

open Finset MeasureTheory
namespace Bisection.Reads

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {R : ℕ}

/-- If at most k outputs read any one label, the variance of their sum is bounded
by k times the sum of the individual variances. -/
theorem read_bound (col : (V → ℝ) → V → Bool) (meas : Measurable col) (μ : Law (V → Bool))
    (law : ∀ A, μ.pr A = (uniforms V).real {x | A (col x)}) (k : ℝ)
    (D : V → Finset V) (small : ∀ i, (#(D i) : ℝ) ≤ k)
    (reads : ∀ w, DependsOn (col · w) {i | w ∈ D i}) (f : V → Bool → ℝ) :
    (μ.variance fun c => ∑ w, f w (c w)) ≤ k * ∑ w, μ.variance fun c => f w (c w) := by
  classical
  obtain ⟨ν, supp, pair⟩ := table_law col meas μ law
  have twice (g : (V → Bool) → ℝ) (s : V → Bool) :
      (ν.ex fun t => (g (t s) - g (t (opposite s))) ^ 2) = 2 * μ.variance g := by
    change (ν.map fun t => (t (fun i => !s i), t s)).ex (fun p => (g p.2 - g p.1) ^ 2) = _
    rw [pair]
    exact μ.ex_ex_sub_sq g
  let h (t : Table V) (w : V) (s : V → Bool) :=
    f w (t s w) - f w (t (opposite s) w)
  have a : (ν.ex fun t => ∑ s, (∑ w, h t w s) ^ 2) ≤
      ν.ex fun t => k * ∑ w, ∑ s, h t w s ^ 2 := by
    apply ν.ex_mono_support
    intro t ht
    obtain ⟨x, rfl⟩ := supp t ht
    refine signs k D small univ _ ?_ ?_
    · intro w s
      have inv : opposite (opposite s) = s := by ext i; simp [opposite]
      simp only [h, inv, neg_sub]
    · intro w s r same
      have eq : col (draw s x) w = col (draw r x) w :=
        reads w fun i hi => by simp only [draw, same i (mem_univ _) hi]
      have rev : col (draw (opposite s) x) w = col (draw (opposite r) x) w :=
        reads w fun i hi => by simp only [draw, opposite, same i (mem_univ _) hi]
      simp only [h, eq, rev]
  have b : (ν.ex fun t => ∑ s, (∑ w, h t w s) ^ 2) =
      Fintype.card (V → Bool) * (2 * μ.variance fun c => ∑ w, f w (c w)) := by
    simp only [Law.ex_sum, h, sum_sub_distrib]
    exact (sum_congr rfl (fun s _ => twice (fun c => ∑ w, f w (c w)) s)).trans (by simp)
  have d (w : V) : (ν.ex fun t => ∑ s, h t w s ^ 2) =
      Fintype.card (V → Bool) * (2 * μ.variance fun c => f w (c w)) := by
    rw [Law.ex_sum]
    exact (sum_congr rfl (fun s _ => twice (fun c => f w (c w)) s)).trans (by simp)
  rw [b, Law.ex_const_mul, Law.ex_sum] at a
  simp only [d, ← mul_sum] at a
  have pos : 0 < (Fintype.card (V → Bool) : ℝ) * 2 := by positivity
  apply le_of_mul_le_mul_left _ pos
  convert a using 1 <;> ring

theorem count_variance (cubic : G.IsRegularOfDegree 3) (col : (V → ℝ) → V → Bool)
    (meas : Measurable col) (μ : Law (V → Bool))
    (law : ∀ A, μ.pr A = (uniforms V).real {x | A (col x)})
    (radius : ∀ w, DependsOn (col · w) {i | G.toSimpleGraph.edist w i ≤ R}) :
    (μ.variance fun c => #(reds c)) ≤ 3 / 4 * 2 ^ R * Fintype.card V := by
  classical
  choose D small near using fun i => exists_ball cubic i R
  have read (w : V) : DependsOn (col · w) {i | w ∈ D i} :=
    fun _ _ e => radius w fun i hi => e _ (near i w (SimpleGraph.edist_comm.trans_le hi))
  let f (_ : V) (b : Bool) : ℝ := if b then 1 else 0
  have one (w : V) : (μ.variance fun c => f w (c w)) ≤ 1 / 4 := by
    simpa using μ.variance_le_of_bounded (fun c => f w (c w)) (l := 0) (u := 1)
      (by intro c _; cases a : c w <;> norm_num [f])
  calc
    _ = μ.variance fun c => ∑ w, f w (c w) := by simp [reds, f]
    _ ≤ 3 * 2 ^ R * ∑ w, μ.variance fun c => f w (c w) :=
      read_bound col meas μ law _ D (fun i => by exact_mod_cast small i) read f
    _ ≤ 3 * 2 ^ R * ∑ _w : V, (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => one w) (by positivity)
    _ = _ := by simp; ring

end Bisection.Reads
