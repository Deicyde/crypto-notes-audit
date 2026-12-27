import Std

/- Counts on a finite product of independent draws. -/
namespace Audit187

def hits (l : List Nat) := l.sum
def pairs (l : List Nat) := (l.map fun x => x*(x-1)).sum
def singles (l : List Nat) := (l.filter (· == 1)).length

theorem indicator (x : Nat) : x ≤ (if x == 1 then 1 else 0) + x*(x-1) := by
  by_cases h : x = 1
  · simp [h]
  · by_cases z : x = 0
    · simp [z]
    · have := Nat.mul_le_mul_left x (show 1 ≤ x-1 by omega)
      omega

theorem count_single (l : List Nat) : hits l ≤ singles l + pairs l := by
  induction l with
  | nil => simp [hits, singles, pairs]
  | cons x l ih =>
    have h := indicator x
    simp only [hits, singles, pairs, List.sum_cons, List.map_cons, List.filter_cons] at *
    split <;> simp_all <;> omega

/-- Under the two factorial moment identities for p=1/D, at least
    one eighth of the masks select exactly one of the w live symbols. -/
theorem isolation (l : List Nat) (w D : Nat) (wp : 0 < w)
    (small : 2*w ≤ D) (large : D ≤ 4*w)
    (first : D*hits l = w*l.length)
    (second : D*(D*pairs l) = (w-1)*(w*l.length)) :
    l.length ≤ 8*singles l := by
  have dp : 0 < D := by omega
  have h := count_single l
  have p : D*pairs l = (w-1)*hits l := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [second, Nat.mul_left_comm D (w-1), first]
  have le : 2*pairs l ≤ hits l := by
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [Nat.mul_left_comm D 2, p, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have half : hits l ≤ 2*singles l := by omega
  apply Nat.le_of_mul_le_mul_left _ wp
  calc
    w*l.length = D*hits l := first.symm
    _ ≤ 4*w*(2*singles l) := Nat.mul_le_mul large half
    _ = w*(8*singles l) := by grind

/-- At most three choices of a bad pair of calls, each with b² bad
    pairs of tapes and one unconstrained tape of size M. -/
theorem majority (b M n : Nat) (bad : n^5*b ≤ M) :
    n^10*(3*b*b*M) ≤ 3*M^3 := by
  calc
    n^10*(3*b*b*M) = 3*((n^5*b)*(n^5*b))*M := by grind
    _ ≤ 3*(M*M)*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul bad bad))
    _ = 3*M^3 := by grind

/-- If n² rows each have isolation failure at most n^(-12), and
    at most n questions each have error at most 3 n^(-10), their
    sum is at most n^(-5). Multiplication clears the denominators. -/
theorem joint_error (n : Nat) (hn : 2 ≤ n) : n^2 + n*(3*n^2) ≤ n^7 := by
  have h2 := Nat.pow_le_pow_right (show 0 < n by omega) (show 2 ≤ 3 by decide)
  have h4 := Nat.pow_le_pow_left hn 4
  have h := Nat.mul_le_mul_left (n^3) h4
  rw [show n*(3*n^2) = 3*n^3 by grind, show n^7 = n^3*n^4 by grind]
  omega

/-- A finite verification of the quantifier swap for a class of
    clocked candidates, assuming a checker on each candidate. -/
def Ultimately (p : Nat → Prop) := ∃ m, ∀ n ≥ m, p n

theorem uniform_answer {S M : Type} (eligible : S → Prop)
    (covers : S → Nat → Prop) (fast : M → Prop)
    (localWin : M → Nat → Prop) (common : Nat → Prop)
    (reduce : ∀ a, eligible a → ∃ b, fast b ∧ Ultimately (fun n => covers a n → localWin b n))
    (combine : ∀ b, fast b → Ultimately (fun n => localWin b n → common n)) :
    ∀ a, eligible a → Ultimately (fun n => covers a n → common n) := by
  intro a ok
  obtain ⟨b, hb, r, hr⟩ := reduce a ok
  obtain ⟨s, hs⟩ := combine b hb
  exact ⟨max r s, fun n hn hit => hs n (by omega) (hr n (by omega) hit)⟩

#print axioms indicator
#print axioms count_single
#print axioms isolation
#print axioms majority
#print axioms joint_error
#print axioms uniform_answer
end Audit187
