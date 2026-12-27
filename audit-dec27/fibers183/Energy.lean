import Aggregate
import Digits

/-!
Count nonempty batches when deleting d coordinates is injective
within each batch. The hypotheses below are upper bounds, so an
embedding into a proper subset of the grid works as well.
-/

namespace Fibers183.Energy

def squares (bs : List Nat) : Nat := (bs.map (fun b => b^2)).sum

private theorem two_terms (a b : Nat) : a*b + b*a ≤ a^2 + b^2 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
    omega

private theorem cross (a : Nat) (bs : List Nat) :
    a * bs.sum + bs.sum * a ≤ bs.length * a^2 + squares bs := by
  induction bs with
  | nil => simp [squares]
  | cons b bs ih =>
    have ab := two_terms a b
    rw [List.sum_cons, Nat.add_mul, Nat.mul_add, List.length_cons, Nat.succ_mul,
      show squares (b :: bs) = b^2 + squares bs from rfl]
    omega

/-- The number of batches times the sum of their squared sizes bounds
the square of the total number of dropped pairs. -/
theorem cauchy (bs : List Nat) : bs.sum^2 ≤ bs.length * squares bs := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    have step := cross a bs
    rw [List.sum_cons, List.length_cons, Nat.succ_mul,
      show squares (a :: bs) = a^2 + squares bs from rfl, Nat.mul_add,
      Nat.pow_two (a + bs.sum), Nat.add_mul, Nat.mul_add, Nat.mul_add,
      ← Nat.pow_two a, ← Nat.pow_two bs.sum]
    omega

/-- With both endpoints' suffix sum fixed, C is the number of possible
ordered suffix pairs. Projection bounds a single batch by C. The entire
ambient grid has at most P*C pairs with that suffix sum. -/
theorem suffix_bound (bs : List Nat) (C P : Nat)
    (projection : ∀ b ∈ bs, b ≤ C) (ambient : bs.sum ≤ P*C) :
    squares bs ≤ P*C^2 := by
  have linear (xs : List Nat) (bound : ∀ b ∈ xs, b ≤ C) :
      squares xs ≤ xs.sum * C := by
    induction xs with
    | nil => simp [squares]
    | cons b xs ih =>
      rw [show squares (b :: xs) = b^2 + squares xs from rfl,
        List.sum_cons, Nat.add_mul, Nat.pow_two]
      exact Nat.add_le_add (Nat.mul_le_mul_left b (bound b (by simp)))
        (ih (fun x hx => bound x (by simp [hx])))
  calc
    squares bs ≤ bs.sum * C := linear bs projection
    _ ≤ P*C * C := Nat.mul_le_mul_right C ambient
    _ = P*C^2 := by rw [Nat.pow_two, Nat.mul_assoc]

abbrev Symbol := Nat × Bool
abbrev Key := List Symbol

/-- One-digit multiplicities 1,1,...,q-1,q-1,q, with a dummy zero. -/
def T (q : Nat) := ((Digits.alphabet q).map (fun i => i.1^2)).sum

theorem digit_identity (q : Nat) : 3 * T q = 2*q^3 + q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have step : T (q+1) = q^2 + ((q+1)^2 + T q) := rfl
    rw [step]
    grind

private theorem square_weight (s : Key) :
    (weight Prod.fst s)^2 = weight (fun i => i.1^2) s := by
  induction s with
  | nil => simp [weight]
  | cons a s ih =>
    change (a.1 * weight Prod.fst s)^2 = a.1^2 * weight (fun i => i.1^2) s
    rw [Nat.mul_pow, ih]

private theorem collect (keys : List Key) (sizes : Key → List Nat) (P : Nat)
    (projection : ∀ s ∈ keys, ∀ b ∈ sizes s, b ≤ weight Prod.fst s)
    (ambient : ∀ s ∈ keys, (sizes s).sum ≤ P * weight Prod.fst s) :
    squares (keys.flatMap sizes) ≤ P * (keys.map (weight fun i => i.1^2)).sum := by
  induction keys with
  | nil => simp [squares]
  | cons a keys ih =>
    have head := suffix_bound (sizes a) _ P (projection a (by simp)) (ambient a (by simp))
    rw [square_weight] at head
    have tail := ih (fun s hs => projection s (by simp [hs]))
      (fun s hs => ambient s (by simp [hs]))
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, Nat.mul_add]
    simpa only [squares, List.map_append, List.sum_append] using Nat.add_le_add head tail

/-- Group the nonempty batches by suffix sum. For d erased digits and
r retained ones this gives (dropped pairs)^2 ≤ B * q^(2d) * T^r.
The geometric hypotheses are exactly the two finite capacity bounds. -/
theorem restricted_bound (q d r : Nat) (sizes : Key → List Nat)
    (projection : ∀ s ∈ words (Digits.alphabet q) r,
      ∀ b ∈ sizes s, b ≤ weight Prod.fst s)
    (ambient : ∀ s ∈ words (Digits.alphabet q) r,
      (sizes s).sum ≤ q^(2*d) * weight Prod.fst s) :
    let bs := (words (Digits.alphabet q) r).flatMap sizes
    bs.sum^2 ≤ bs.length * (q^(2*d) * (T q)^r) := by
  have total := collect _ sizes _ projection ambient
  rw [words_sum] at total
  exact Nat.le_trans (cauchy _) (Nat.mul_le_mul_left _ total)

#print axioms cauchy
#print axioms suffix_bound
#print axioms digit_identity
#print axioms restricted_bound

end Fibers183.Energy
