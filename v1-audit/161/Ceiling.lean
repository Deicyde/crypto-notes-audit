import Std

namespace ShortMapAudit

theorem power (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- An order below q forces L times its binary logarithm above 2l.
Here L is log2 of the requested exposing parameter. -/
theorem obstruction (b q k L l : Nat) (hb : 0 < b) (hk : 0 < k)
    (room : 2*l ≤ b*q) (budget : (b+2)*b*(q/k) < L)
    (short : 2 * 2^b * (2^k * k) < q) :
    2^k < L ∧ 2*l < L*k := by
  let r := q/k
  have c : 2^k*k ≤ q :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (n := b) (by decide : 0 < 2)))) (Nat.le_of_lt short)
  have kr : 2^k ≤ r := (Nat.le_div_iff_mul_le hk).mpr c
  have positive : 1 ≤ r := Nat.le_trans (show 0 < 2^k from Nat.pow_pos (by decide)) kr
  have qbound : q < 2*r*k := by
    have lt : q < (r+1)*k := Nat.lt_of_not_ge fun h => by
      have bound : r+1 ≤ r := (Nat.le_div_iff_mul_le hk).mpr h
      omega
    exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right _ (by omega))
  have lower : 2*(b*r) ≤ (b+2)*b*r := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have a : 2*(b*r) < L := Nat.lt_of_le_of_lt lower budget
  have ra : r ≤ b*r := Nat.le_mul_of_pos_left _ hb
  refine ⟨by omega, Nat.lt_of_le_of_lt room ?_⟩
  calc
    b*q < b*(2*r*k) := Nat.mul_lt_mul_of_pos_left qbound hb
    _ = (2*(b*r))*k := by rw [← Nat.mul_assoc, Nat.mul_left_comm b 2 r]
    _ < L*k := Nat.mul_lt_mul_of_pos_right a hk

theorem allOrders (b q k L l : Nat) (hb : 0 < b) (hk : 0 < k)
    (room : 2*l ≤ b*q) (budget : (b+2)*b*(q/k) < L) (tiny : L*L ≤ 2*l) :
    q ≤ 2 * 2^b * (2^k * k) := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨large, bound⟩ := obstruction b q k L l hb hk room budget short
  have small := Nat.mul_le_mul_left L (Nat.le_trans (Nat.le_of_lt (power k)) (Nat.le_of_lt large))
  omega

/-- For each bilinear input pair we have a coefficient row headed by it.
Every other pair in that row uses a strict bitwise extension of the first
exponent, so it has fewer missing bits. No nonzero column dependence exists. -/
theorem independent {α : Type} (missing : α → Nat) (tail : α → List α)
    (triangular : ∀ a b, b ∈ tail a → missing b < missing a)
    (z : α → Bool)
    (zero : ∀ a, ((a :: tail a).map z).foldr Bool.xor false = false) :
    ∀ a, z a = false := by
  suffices bounded : ∀ n a, missing a < n → z a = false from fun a => bounded _ a (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
    intro a h
    have sum (l : List α) (ok : ∀ b ∈ l, missing b < n) :
        (l.map z).foldr Bool.xor false = false := by
      induction l with
      | nil => rfl
      | cons b l inner =>
        have head := ih b (ok b (by simp))
        have rest := inner (fun c hc => ok c (by simp [hc]))
        rw [List.map_cons, List.foldr_cons, head, rest]
        rfl
    have low := sum (tail a) (fun b hb => by have := triangular a b hb; omega)
    have eq := zero a
    rw [List.map_cons, List.foldr_cons, low] at eq
    simpa using eq

#print axioms independent

#print axioms obstruction
#print axioms allOrders
end ShortMapAudit
