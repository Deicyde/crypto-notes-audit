import Mathlib

open Finset
namespace Bisection.Reads

variable {V : Type} [Fintype V]

def opposite (s : V → Bool) : V → Bool := fun i => !s i

variable [DecidableEq V]

def toggle (v : V) (s : V → Bool) : V → Bool := fun i => if i = v then !s i else s i

theorem toggle_twice (v : V) : Function.Involutive (toggle v) := by
  intro s
  funext i
  by_cases hi : i = v <;> simp [toggle, hi]

theorem split_sq (v : V) (g : (V → Bool) → ℝ) :
    (∑ s, g s ^ 2) = (∑ s, ((g s + g (toggle v s)) / 2) ^ 2) +
      ∑ s, ((g s - g (toggle v s)) / 2) ^ 2 := by
  have h := Equiv.sum_comp (toggle_twice v).toPerm (fun s => g s ^ 2)
  change ∑ s, g (toggle v s) ^ 2 = ∑ s, g s ^ 2 at h
  rw [← sum_add_distrib]
  calc
    _ = ((∑ s, g s ^ 2) + (∑ s, g (toggle v s) ^ 2)) / 2 := by rw [h]; ring
    _ = _ := by rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun s _ => by ring

/-- An odd family on the sign cube. Each bit can affect at most k summands. -/
theorem signs (k : ℝ) (D : V → Finset V) (small : ∀ i, (#(D i) : ℝ) ≤ k)
    (T : Finset V) (h : V → (V → Bool) → ℝ)
    (odd : ∀ w s, h w (opposite s) = -h w s)
    (reads : ∀ w s t, (∀ i ∈ T, w ∈ D i → s i = t i) → h w s = h w t) :
    (∑ s, (∑ w, h w s) ^ 2) ≤ k * ∑ w, ∑ s, h w s ^ 2 := by
  induction T using Finset.induction_on generalizing h with
  | empty =>
    have z (w : V) (s : V → Bool) : h w s = 0 := by
      linarith [odd w s, reads w (opposite s) s (by simp)]
    simp [z]
  | @insert i T hi ih =>
    let p (w : V) (s : V → Bool) := (h w s + h w (toggle i s)) / 2
    let m (w : V) (s : V → Bool) := (h w s - h w (toggle i s)) / 2
    have hp := ih p (by
      intro w s
      have e : toggle i (opposite s) = opposite (toggle i s) := by
        funext j
        by_cases eq : j = i <;> simp [opposite, toggle, eq]
      dsimp [p]
      rw [e, odd, odd]; ring) (by
      intro w s t a
      dsimp [p]
      by_cases eq : s i = t i
      · rw [reads w s t (by
              intro j hj hj'
              rcases mem_insert.mp hj with rfl|hj
              · exact eq
              · exact a j hj hj'), reads w (toggle i s) (toggle i t) (by
              intro j hj hj'
              by_cases e : j = i
              · simp [toggle, e, eq]
              · simpa [toggle, e] using a j ((mem_insert.mp hj).resolve_left e) hj')]
      · have ne : s i = !t i := by cases hs : s i <;> cases ht : t i <;> simp [hs, ht] at eq ⊢
        rw [reads w s (toggle i t) (by
              intro j hj hj'
              by_cases e : j = i
              · simp [toggle, e, ne]
              · simpa [toggle, e] using a j ((mem_insert.mp hj).resolve_left e) hj'),
            reads w (toggle i s) t (by
              intro j hj hj'
              by_cases e : j = i
              · simp [toggle, e, ne]
              · simpa [toggle, e] using a j ((mem_insert.mp hj).resolve_left e) hj')]
        ring)
    have hm (s : V → Bool) : (∑ w, m w s) ^ 2 ≤ k * ∑ w, m w s ^ 2 := by
      have z (w : V) (hw : w ∉ D i) : m w s = 0 := by
        have a := reads w s (toggle i s) (by
          intro j _ hj
          by_cases e : j = i
          · subst j; contradiction
          · simp [toggle, e])
        simp [m, a]
      rw [← sum_subset (subset_univ (D i)) (f := fun w => m w s) (fun w _ hw => z w hw)]
      refine (sq_sum_le_card_mul_sum_sq (f := fun w => m w s) (s := D i)).trans ?_
      exact mul_le_mul (small i) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
        (by positivity) ((Nat.cast_nonneg _).trans (small i))
    have bound := sum_le_sum (s := univ) fun s _ => hm s
    rw [← mul_sum, sum_comm (f := fun s w => m w s ^ 2)] at bound
    have lhs := split_sq i (fun s => ∑ w, h w s)
    simp only [← sum_add_distrib, ← sum_sub_distrib, sum_div] at lhs
    have rhs : (∑ w, ∑ s, h w s ^ 2) = (∑ w, ∑ s, p w s ^ 2) + ∑ w, ∑ s, m w s ^ 2 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun w _ => split_sq i (h w)
    rw [lhs, rhs, mul_add, sum_add_distrib]
    exact add_le_add hp bound

end Bisection.Reads
