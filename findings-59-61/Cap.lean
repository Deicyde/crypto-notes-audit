import Std

/- Finding 60. Durability is a minimum over u = c - 1. The cost at u is
   the number of variables surviving u+1 further rounds plus k*u.
   Capping leaves h = m-j rounds to go. -/
namespace LifetimeCap

def HasMin (f : Nat → Nat) (r : Nat) : Prop :=
  (∀ u, r ≤ f u) ∧ ∃ u, f u = r

theorem clipped_min (f : Nat → Nat) (k h r : Nat) (cost : ∀ u, k*u ≤ f u)
    (best : HasMin f r) :
    HasMin (fun u => if u < h then f u else k*u) (min r (k*h)) := by
  obtain ⟨lower, v, hit⟩ := best
  constructor
  · intro u
    by_cases early : u < h
    · simp only [early, ↓reduceIte]
      exact Nat.le_trans (Nat.min_le_left _ _) (lower u)
    · simp only [early, ↓reduceIte]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left _ (by omega))
  · by_cases clipped : k*h ≤ r
    · exact ⟨h, by simp [Nat.min_eq_right clipped]⟩
    · have early : v < h := by
        apply Classical.byContradiction
        intro late
        have := Nat.mul_le_mul_left k (show h ≤ v by omega)
        have := cost v
        omega
      exact ⟨v, by simp [early, hit, Nat.min_eq_left (show r ≤ k*h by omega)]⟩

/-- Let a,r be size and durability of a capped winner that is good,
    with r measured before the cap. Every original winner b,s must
    be good, or the chosen candidate is itself an original good winner. -/
theorem no_bad_to_good (k t a r b s : Nat)
    (good : a < min r t + k)
    (wins : b + min s t ≤ a + min r t)
    (bad : s + k ≤ b) :
    a < r + k ∧ b + s ≤ a + r := by
  omega

/-- For a flip from good to bad, choose an original good winner a,r
    and a capped winner b,s. If a ties the capped winner, it too must
    be bad after the cap. The cutoff is t = k*(m-j). -/
theorem flip_requires (k t d a r b s : Nat) (pos : 0 < k)
    (dur : r ≤ a) (degreeA : a ≤ d) (degreeB : b ≤ d)
    (good : a < r + k) (wins : b + s ≤ a + r)
    (bad : min s t + k ≤ b) (wins' : a + min r t ≤ b + min s t)
    (ties : a + min r t = b + min s t → min r t + k ≤ a) :
    k ≤ d ∧ t < d ∧ (t + k ≤ d ∨ 2*t + k + 2 ≤ 2*d) := by
  omega

/-- For d = k*q + u, a flip in round m-h forces h < q,
    with just one possible extra round at h = q. -/
theorem flip_window (k q u h : Nat) (small : u < k)
    (conds : k ≤ k*q + u ∧ k*h < k*q + u ∧
      (k*h + k ≤ k*q + u ∨ 2*(k*h) + k + 2 ≤ 2*(k*q + u))) :
    h < q ∨ (h = q ∧ 0 < q ∧ k + 2 ≤ 2*u) := by
  have hi : h ≤ q := by
    apply Classical.byContradiction
    intro high
    have := Nat.mul_le_mul_left k (show q + 1 ≤ h by omega)
    rw [Nat.mul_succ] at this
    omega
  have pos : 0 < q := by
    apply Classical.byContradiction
    intro nil
    rw [show q = 0 by omega, Nat.mul_zero] at conds
    omega
  by_cases final : h = q
  · subst h
    omega
  · omega

/-- Use the degree hypothesis to count the maximum fraction of affected
    rounds. In the exceptional case m is at least 20*q+11. -/
theorem fraction (k q u m n : Nat) (pos : 0 < k) (low : 20 * (k*q + u) ≤ k*m)
    (count : n ≤ q ∨ (n ≤ q+1 ∧ 0 < q ∧ k+2 ≤ 2*u)) :
    31*n ≤ 2*m := by
  have distribute : k * (20*q) = 20*(k*q) := by
    rw [← Nat.mul_assoc, Nat.mul_comm k 20, Nat.mul_assoc]
  rw [Nat.mul_add] at low
  rcases count with normal | extra
  · have size : 20*q ≤ m :=
      Nat.le_of_mul_le_mul_left (show k*(20*q) ≤ k*m by omega) pos
    omega
  · have enough : k * (20*q + 10) < k*m := by
      rw [Nat.mul_add, distribute, Nat.mul_comm k 10]
      omega
    have size : 20*q + 10 < m := by
      apply Classical.byContradiction
      intro small
      have := Nat.mul_le_mul_left k (show m ≤ 20*q+10 by omega)
      omega
    omega

#print axioms clipped_min
#print axioms no_bad_to_good
#print axioms flip_requires
#print axioms flip_window
#print axioms fraction
end LifetimeCap
