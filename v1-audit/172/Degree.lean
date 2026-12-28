import Shared.ProofSystems.Algebraic

/- An upper bound on the degree reached at each price in the shared proof system. -/
namespace GateCost
open ProofSystems MvPolynomial
variable {K V : Type} [Field K]

theorem height {A : MvPolynomial V K → Prop} {b : ℕ}
    (base : ∀ p, A p → p.totalDegree ≤ b)
    {lines : List (MvPolynomial V K)} (valid : Derivation (PolynomialCalculus.Infers A) lines) :
    ∀ p ∈ lines, p.totalDegree ≤ b + monomialCount lines := by
  induction valid with
  | nil => simp
  | @cons earlier premises line _ step used ih =>
    intro p mem
    rw [show monomialCount (line :: earlier) = line.support.card + monomialCount earlier by
      simp [monomialCount]]
    rcases List.mem_cons.mp mem with rfl | old
    · cases step with
      | given h => exact le_trans (base p h) (by omega)
      | combine a c r s =>
        have hr := ih r (used (by simp))
        have hs := ih s (used (by simp))
        have h1 := totalDegree_mul (C a) r
        have h2 := totalDegree_mul (C c) s
        rw [totalDegree_C] at h1 h2
        apply (totalDegree_add _ _).trans
        omega
      | multiply v r =>
        have hr := ih r (used (by simp))
        by_cases e : X v * r = 0
        · rw [e, totalDegree_zero]
          omega
        have nz : 0 < (X v * r).support.card := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp e))
        apply (totalDegree_mul _ _).trans
        rw [totalDegree_X]
        omega
    · have := ih p old
      omega

/-- The projected OR equation has the cost bound over every field. -/
theorem projected {A : MvPolynomial V K → Prop} (base : ∀ p, A p → p.totalDegree ≤ 3)
    {lines : List (MvPolynomial V K)} (valid : Derivation (PolynomialCalculus.Infers A) lines)
    (a b y : V) (D : ℕ) (big : 3 ≤ D)
    (present : X y ^ D + (X a * X b - X a - X b) ∈ lines) :
    D ≤ 3 + monomialCount lines := by
  have low : (X a * X b - X a - X b : MvPolynomial V K).totalDegree ≤ 2 := by
    have h := totalDegree_mul (X a : MvPolynomial V K) (X b)
    have g := totalDegree_sub (X a * X b : MvPolynomial V K) (X a)
    apply (totalDegree_sub _ _).trans
    rw [totalDegree_X, totalDegree_X] at h
    rw [totalDegree_X] at g ⊢
    omega
  have h := height base valid _ present
  rw [totalDegree_add_eq_left_of_totalDegree_lt (by rw [totalDegree_X_pow]; omega),
    totalDegree_X_pow] at h
  exact h

theorem value (a b y : Bool) (D : ℕ) (pos : 0 < D) :
    ((if y then 1 else 0 : K) ^ D +
      ((if a then 1 else 0 : K) * (if b then 1 else 0) -
        (if a then 1 else 0) - (if b then 1 else 0)) = 0) ↔ y = (a || b) := by
  cases a <;> cases b <;> cases y <;> simp [zero_pow pos.ne']

#print axioms height
#print axioms projected
#print axioms value
end GateCost
