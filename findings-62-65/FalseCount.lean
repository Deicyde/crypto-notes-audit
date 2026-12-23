import Std

/- Independent parts of the transfer to the actual numbered CNF. -/
namespace FalseCount

def count (xs : List Int) : Int := (xs.map (fun a => a % 2)).sum
def half (xs : List Int) : Int := (xs.map (fun a => -(a / 2))).sum

theorem decompose (xs : List Int) :
    count xs = xs.sum + 2 * half xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [count, half, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem odd_form (xs : List Int) (flow : xs.sum = 1) :
    count xs = 2 * (half xs - (-1)) - 1 := by
  rw [decompose, flow]
  omega

-- Each port pattern asks for a particular view of an edge.
-- A pair of different requests for a loop cannot match.
theorem incompatible {A : Type} (seen a b : A) (h : a ≠ b) :
    ¬ (seen = a ∧ seen = b) := by
  rintro ⟨rfl, rfl⟩
  exact h rfl

theorem charge_unchanged (cross a b : Nat) :
    (cross + a + a + b + b) % 2 = cross % 2 := by omega

-- For an address table on a loop, fixing entry zero still leaves
-- arbitrary prescribed differences with every other entry.
theorem differences {A : Type} (zero : A) (target : A → Bool)
    (h : target zero = false) (base : Bool) :
    ∃ y : A → Bool, y zero = base ∧ ∀ i, (y zero ^^ y i) = target i := by
  refine ⟨fun i => base ^^ target i, by simp [h], ?_⟩
  intro i
  change ((base ^^ target zero) ^^ (base ^^ target i)) = target i
  rw [h]
  cases base <;> cases target i <;> decide

theorem census : 2^20 - 2^8 = 1048320 ∧ 4096 * 2^8 = 2^20 := by decide
#print axioms decompose
#print axioms odd_form
#print axioms incompatible
#print axioms charge_unchanged
#print axioms differences
#print axioms census
end FalseCount
