import Std

namespace SupportCheck

/-- Two distinct private witnesses cannot both occur in one total order. -/
theorem exclusive {ι α : Type} (S Z : ι → α → Prop) (rank : α → Nat)
    (cross : ∀ i j, i ≠ j → ∃ x, S i x ∧ Z j x) {i j : ι}
    (hi : ∀ x y, S i x → Z i y → rank x < rank y)
    (hj : ∀ x y, S j x → Z j y → rank x < rank y) : i = j := by
  by_cases eq : i = j
  · exact eq
  obtain ⟨a, ai, aj⟩ := cross i j eq
  obtain ⟨b, bj, bi⟩ := cross j i (Ne.symm eq)
  exact False.elim ((Nat.lt_asymm (hi a b ai bi)) (hj b a bj aj))

/-- If the only q-subset available is K, even one extra surviving index
would give a different q-subset by exchange. -/
theorem uniqueSurvivors {α : Type} (K U : α → Prop)
    (inside : ∀ x, K x → U x) (nonempty : ∃ x, K x)
    (noSwap : ∀ x y, K x → U y → ¬K y →
      ¬∀ z, ((K z ∧ z ≠ x) ∨ z = y) → U z) :
    ∀ z, U z ↔ K z := by
  obtain ⟨x, hx⟩ := nonempty
  intro y
  refine ⟨fun hy => ?_, inside y⟩
  by_cases h : K y
  · exact h
  apply False.elim
  apply noSwap x y hx hy h
  intro z hz
  rcases hz with ⟨hk, _⟩ | rfl
  · exact inside z hk
  · exact hy

/-- Numeric margins needed after the tail length N and c are chosen. -/
theorem margins (N c r q s : Nat) (hc : 1 ≤ c ∧ c ≤ 3)
    (hq : 2 ≤ q) (hs : 15*q ≤ s) (hN : 2*q+18 ≤ N)
    (eq : 3*r+c = N+q) :
    r+q+(N-c) = 4*r ∧ 16*q ≤ s+q ∧ q ≤ r ∧ r < N/2-c := by
  omega

#print axioms exclusive
#print axioms uniqueSurvivors
#print axioms margins
end SupportCheck
