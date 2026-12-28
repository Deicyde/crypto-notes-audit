/-- Paper index before shifting by κb. The remaining lifetime vector
    supplied to this definition has already had b subtracted. -/
def shiftGuess (κ b : ℕ) (D : ℤ) : ℕ := (D - ↑(κ*b)).toNat

theorem guess_conditions {D : ℤ} :
    W ∈ candidates κ life (shiftGuess κ b D) ↔
      (∀ i ∈ W, 0 < life i) ∧ ∀ c : ℕ,
        D ≤ ↑(#{i ∈ W | c < life i} + κ * (b+c)) := by
  rw [mem_candidates]
  apply and_congr_right'
  constructor
  · intro lower c
    have upper := durability_le κ life W c
    rw [Nat.mul_add]
    unfold shiftGuess at lower
    omega
  · intro lower
    apply le_durability
    intro c
    have := lower c
    rw [Nat.mul_add] at this
    unfold shiftGuess
    omega

/-- A degree test on values equals the monomial test for the actual derivative.
    Differentiate a low-degree representative along the remaining variables. -/
theorem derivative_criterion {k : ℕ} :
    HasCubeDegreeLE (Q.deriv W) k ↔ ∀ S ∈ Q.monomials, W ⊆ S → #S ≤ #W + k := by
  refine ⟨?_, Q.degree_deriv⟩
  intro low S hS sub
  obtain ⟨R, small, agree⟩ := Multilinear.exists_eval_eq low
  have same (V : Finset ι) (disj : Disjoint V W) : R.deriv V = Q.deriv (V ∪ W) := by
    induction V using Finset.induction_on with
    | empty => simpa using agree
    | insert i V hi ih =>
      rw [Finset.disjoint_insert_left] at disj
      ext x
      rw [insert_union, R.deriv_insert hi, Q.deriv_insert (by simp [hi, disj.1]), ih disj.2]
  have nonzero : S \ W ∈ R.monomials := by
    rw [Multilinear.mem_monomials, ← R.deriv_origin, same _ sdiff_disjoint, sdiff_union_of_subset sub,
      Q.deriv_origin, ← Multilinear.mem_monomials]
    exact hS
  have := small _ nonzero
  have := card_sdiff_add_card_eq_card sub
  omega

/-- Strict window below the greatest nonempty guess, expressed by a
    universal inequality so no maximum is needed on an empty instance. -/
structure Printed (κ b : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (D : ℤ) : Prop where
  nonempty : (derivUnion κ Q life (shiftGuess κ b D)).Nonempty
  window : ∀ E : ℤ, (derivUnion κ Q life (shiftGuess κ b E)).Nonempty → E < D + ↑(2*(κ*b))
  degree : ∀ W ∈ candidates κ life (shiftGuess κ b D), ∀ S ∈ Q.monomials, W ⊆ S → #S ≤ #W + 3*(κ*b)

theorem shift_up (κ b D : ℕ) : shiftGuess κ b (↑D + ↑(κ*b)) = D := by
  unfold shiftGuess
  omega

theorem Printed.toTest {D : ℤ} (h : Printed κ b Q life D) :
    Admissible κ b Q life (shiftGuess κ b D) := by
  refine ⟨h.nonempty,?_,fun W hw => derivative_criterion.mpr (h.degree W hw)⟩
  intro E ne
  have small := h.window (↑E + ↑(κ*b)) (by rwa [shift_up])
  unfold shiftGuess
  omega

theorem Admissible.toPrinted (h : Admissible κ b Q life D) :
    Printed κ b Q life (↑D + ↑(κ*b)) := by
  refine ⟨by rw [shift_up]; exact h.nonempty,?_,by rw [shift_up]; exact fun W hw => derivative_criterion.mp (h.low_degree W hw)⟩
  intro E ne
  have small := h.near_largest _ ne
  unfold shiftGuess at small
  omega

open Classical in
def admissibleUnions (κ b : ℕ) (Q : Multilinear ι) (life : ι → ℕ) : Finset (Set (ι → Bool)) :=
  {B | ∃ D : ℤ, Printed κ b Q life D ∧ derivUnion κ Q life (shiftGuess κ b D) = B}

theorem mem_admissibleUnions {B : Set (ι → Bool)} :
    B ∈ admissibleUnions κ b Q life ↔ ∃ D, Admissible κ b Q life D ∧ derivUnion κ Q life D = B := by
  simp only [admissibleUnions, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨D,h,rfl⟩
    exact ⟨_,h.toTest,rfl⟩
  · rintro ⟨D,h,rfl⟩
    exact ⟨_,h.toPrinted,by rw [shift_up]⟩
