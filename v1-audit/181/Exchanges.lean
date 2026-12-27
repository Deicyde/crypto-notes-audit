import Std

namespace Exchanges

/-- The full test. One number of fixed-point swaps works at all three periods. -/
def joint (a b c : Nat) : Prop :=
  ∃ e : Nat, a % 2 = e % 2 ∧ b % 3 = 0 ∧ c % 4 = (2 * e) % 4

/-- The weaker test allows two different choices. -/
def separate (a b c : Nat) : Prop :=
  (∃ e : Nat, a % 2 = e % 2) ∧ b % 3 = 0 ∧ (∃ f : Nat, c % 4 = (2 * f) % 4)

theorem quotient (a b c : Nat) :
    joint a b c ↔ b % 3 = 0 ∧ c % 4 = (2*a) % 4 := by
  constructor
  · rintro ⟨e, h, z, u⟩
    exact ⟨z, by omega⟩
  · rintro ⟨z, u⟩
    exact ⟨a, rfl, z, u⟩

theorem truePowers (j : Nat) : joint j j j ↔ j % 12 = 0 := by
  rw [quotient]
  omega

theorem falsePositives (j : Nat) : (separate j j j ∧ ¬joint j j j) ↔ j % 12 = 6 := by
  rw [truePowers]
  constructor
  · rintro ⟨⟨_, h, f, e⟩, hn⟩
    omega
  · intro h
    exact ⟨⟨⟨j, rfl⟩, by omega, ⟨1, by omega⟩⟩, by omega⟩

/-- Every residue triple differs from some power by an allowed exchange. -/
theorem onto (a b c : Nat) : ∃ j : Nat, j < 12 ∧
    b % 3 = j % 3 ∧ (c + 2*a) % 4 = (j + 2*j) % 4 := by
  refine ⟨(4*b+3*(c+2*a)) % 12, Nat.mod_lt _ (by decide), ?_, ?_⟩ <;> omega

#print axioms quotient
#print axioms truePowers
#print axioms falsePositives
#print axioms onto
end Exchanges
