import Std

/- A diagonal argument for bad instances at arbitrarily small
   signal-to-success ratios. No asymptotic library is needed. -/
namespace Rotation188

def Diverges (u : Nat → Nat) := ∀ k, ∃ N, ∀ n ≥ N, k ≤ u n

theorem indexStrict {m : Nat → Nat} (step : ∀ t, m t < m (t+1)) :
    ∀ i j, i < j → m i < m j := by
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro lt
    have h := step j
    by_cases e : i = j
    · subst i; exact h
    · exact Nat.lt_trans (ih (by omega)) h

/-- Given failures at arbitrary large n for each candidate constant k,
    pick one divergent k(n) still witnessing arbitrarily late failures.
    No common effectiveness or monotonicity of failures is assumed. -/
theorem diagonal (bad : Nat → Nat → Prop)
    (dense : ∀ k N, ∃ n ≥ N, bad n k) :
    ∃ u : Nat → Nat, Diverges u ∧ ∀ N, ∃ n ≥ N, bad n (u n) := by
  classical
  let f := fun k N => Classical.choose (dense k N)
  have hf (k N) : N ≤ f k N ∧ bad (f k N) k := Classical.choose_spec (dense k N)
  let m := Nat.rec (motive := fun _ => Nat) (f 0 0) (fun t r => f (t+1) (r+1))
  have step (t) : m t < m (t+1) := (hf (t+1) (m t+1)).1
  have fail (t) : bad (m t) t := by
    cases t with
    | zero => exact (hf 0 0).2
    | succ t => exact (hf (t+1) (m t+1)).2
  have grow := indexStrict step
  let u := fun n => if h : ∃ t, m t = n then Classical.choose h else n
  have inverse (t) : u (m t) = t := by
    have e : ∃ s, m s = m t := ⟨t,rfl⟩
    unfold u
    rw [dite_eq_left e]
    have eq := Classical.choose_spec e
    have h₁ := grow (Classical.choose e) t
    have h₂ := grow t (Classical.choose e)
    omega
  refine ⟨u, ?_, ?_⟩
  · intro k
    refine ⟨max k (m k),fun n hn => ?_⟩
    by_cases h : ∃ t, m t = n
    · obtain ⟨t,rfl⟩ := h
      rw [inverse]
      have := grow t k
      omega
    · unfold u
      rw [dite_eq_right h]
      omega
  · intro N
    have bound (t) : t ≤ m t := by
      induction t with
      | zero => omega
      | succ t ih => have := step t; omega
    refine ⟨m N, bound N, ?_⟩
    rw [inverse]
    exact fail N

/-- Excluding weak signals at *every* trial probability gives a
    pointwise upper bound by using the actual success probability. -/
theorem inverseBound (q floor cost scale : Rat) (hq : q ≤ 1)
    (avoid : ∀ p, floor ≤ p → p ≤ 1 → cost ≤ p * scale → q < p) :
    q < floor ∨ q*scale < cost := by
  by_cases h : floor ≤ q
  · have := avoid q h hq
    grind
  · grind

#print axioms indexStrict
#print axioms diagonal
#print axioms inverseBound
end Rotation188
