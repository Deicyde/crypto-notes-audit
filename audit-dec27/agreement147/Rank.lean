import Std

/- Unnormalized counts, avoiding any assumption of independent ranks.
   A row holds the binomial coefficient and the number of maximal chains
   that see an output change at that rank. -/
namespace Rank147

structure Row where
  weight : Nat
  hit : Nat

def mass (rows : List Row) := (rows.map Row.weight).sum
def visits (rows : List Row) := (rows.map Row.hit).sum
def value (rows : List Row) := (rows.map fun r => r.weight * r.hit).sum

theorem selected (xs : List Row) (t H : Nat)
    (good : ∀ x ∈ xs, t ≤ x.weight ∧ x.hit ≤ H) :
    value xs + t * (xs.length * H) ≤ mass xs * H + t * visits xs := by
  induction xs with
  | nil => simp [value,mass,visits]
  | cons x xs ih =>
    have g := good x (.head _)
    have step : x.weight * x.hit + t * H ≤ x.weight * H + t * x.hit := by
      have h := Nat.mul_le_mul_right (H - x.hit) g.1
      rw [Nat.mul_sub,Nat.mul_sub] at h
      have h' := Nat.mul_le_mul_left x.weight g.2
      omega
    have tail := ih fun y hy => good y (.tail _ hy)
    simp only [value,mass,visits,List.map_cons,List.sum_cons,List.length_cons,
      Nat.add_mul,Nat.one_mul,Nat.mul_add] at tail ⊢
    omega

theorem remainder (ys : List Row) (t : Nat)
    (small : ∀ y ∈ ys, y.weight ≤ t) :
    value ys ≤ t * visits ys := by
  induction ys with
  | nil => simp [value,visits]
  | cons y ys ih =>
    have step := Nat.mul_le_mul_right y.hit (small y (.head _))
    have tail := ih fun z hz => small z (.tail _ hz)
    simp only [value,visits,List.map_cons,List.sum_cons,Nat.mul_add] at tail ⊢
    omega

theorem top (xs ys : List Row) (t H : Nat)
    (good : ∀ x ∈ xs, t ≤ x.weight ∧ x.hit ≤ H)
    (small : ∀ y ∈ ys, y.weight ≤ t)
    (budget : visits xs + visits ys ≤ xs.length * H) :
    value xs + value ys ≤ mass xs * H := by
  have a := selected xs t H good
  have b := remainder ys t small
  have c := Nat.mul_le_mul_left t budget
  rw [Nat.mul_add] at c
  omega

/-- There are 2N vertices of degree n and H chains. Only the aggregate
    edge incidence identities are hypotheses. -/
theorem agreement (xs ys : List Row) (t H n N right wrong cut : Nat)
    (nPos : 0 < n) (hPos : 0 < H)
    (good : ∀ x ∈ xs, t ≤ x.weight ∧ x.hit ≤ H)
    (small : ∀ y ∈ ys, y.weight ≤ t)
    (budget : visits xs + visits ys ≤ xs.length * H)
    (incidence : cut * H = n * (value xs + value ys))
    (uncut : n * N ≤ cut + n * wrong) (total : right + wrong = 2*N) :
    right ≤ N + mass xs := by
  have weighted := Nat.mul_le_mul_left n (top xs ys t H good small budget)
  rw [← incidence,← Nat.mul_assoc] at weighted
  have b := Nat.le_of_mul_le_mul_right weighted hPos
  have c : n * N ≤ n * (mass xs + wrong) := by rw [Nat.mul_add]; omega
  have := Nat.le_of_mul_le_mul_left c nPos
  omega

#print axioms selected
#print axioms remainder
#print axioms top
#print axioms agreement
end Rank147
