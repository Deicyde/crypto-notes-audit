import Std

/- The prediction lists may have repeated symbols. All scores and squared
   deviations are integer counts with denominators cleared. -/
namespace Decode184

variable {α : Type}

def best (score : α → Nat) (start : α) : List α → α
  | [] => start
  | a :: xs => best score (if score start < score a then a else start) xs

theorem bestScore (score : α → Nat) (xs : List α) (start y : α)
    (seen : y = start ∨ y ∈ xs) : score y ≤ score (best score start xs) := by
  induction xs generalizing start y with
  | nil =>
    simp at seen
    exact seen ▸ Nat.le_refl _
  | cons a xs ih =>
    have top : score start ≤ score (if score start < score a then a else start) ∧
        score a ≤ score (if score start < score a then a else start) := by split <;> omega
    have grown := ih (if score start < score a then a else start) _ (.inl rfl)
    rw [best]
    simp only [List.mem_cons] at seen
    rcases seen with rfl | rfl | h
    · exact Nat.le_trans top.1 grown
    · exact Nat.le_trans top.2 grown
    · exact ih _ _ (.inr h)

variable [DecidableEq α]

def vote (start : α) (xs : List α) : α := best (fun a => xs.count a) start xs

theorem disjointCount (xs : List α) {a b : α} (ne : a ≠ b) :
    xs.count a + xs.count b ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = a
    · subst x
      rw [List.count_cons_self, List.count_cons_of_ne ne, List.length_cons]
      omega
    · rw [List.count_cons_of_ne h, List.count_cons, List.length_cons]
      split <;> omega

theorem wrongVote {truth start : α} {xs : List α} (wrong : vote start xs ≠ truth) :
    xs.length ≤ 2 * (xs.length - xs.count truth) := by
  by_cases mem : truth ∈ xs
  · have top : xs.count truth ≤ xs.count (vote start xs) :=
      bestScore (fun a => xs.count a) xs start truth (.inr mem)
    have := disjointCount xs wrong
    omega
  · rw [List.count_eq_zero_of_not_mem mem]
    omega

/-- After taking a plurality on each equal-sized fibre. -/
theorem initial {N m b h : Nat} (width : 0 < b) (global : 2^17 * h ≤ N * b)
    (charge : m * b ≤ 2 * h) : 2^16 * m ≤ N := by
  apply Nat.le_of_mul_le_mul_right _ width
  rw [Nat.mul_assoc]
  omega

structure Row (α : Type) where
  actual : α
  predictions : List α
  hits : Nat
  badDirections : Nat

/-- hits counts erroneous neighbor occurrences among the 10P slots.
    Predictions on supported directions with all neighbors correct must agree. -/
def Valid (P : Nat) (r : Row α) : Prop :=
  r.predictions.length = P ∧ 8 * r.badDirections ≤ P ∧
  r.predictions.length - r.predictions.count r.actual ≤ r.badDirections + r.hits

def miss (start : α) (r : Row α) : Nat := if vote start r.predictions = r.actual then 0 else 1

/-- Only the positive part of the deviation is needed. -/
def square (N P m : Nat) (r : Row α) : Nat := (N * r.hits - 10 * P * m)^2

theorem rowCharge (start : α) {N P m : Nat} (small : 160 * m ≤ N)
    {r : Row α} (valid : Valid P r) :
    (10 * P * N)^2 * miss start r ≤ 1024 * square N P m r := by
  unfold miss square
  split
  next => simp
  next h =>
    rw [Nat.mul_one]
    obtain ⟨size, few, covering⟩ := valid
    have := wrongVote h
    have many : 3 * P ≤ 8 * r.hits := by omega
    have a := Nat.mul_le_mul_right N many
    rw [Nat.mul_assoc 3, Nat.mul_assoc 8, Nat.mul_comm r.hits N] at a
    have b := Nat.mul_le_mul_left P small
    rw [← Nat.mul_assoc, Nat.mul_comm P 160, Nat.mul_assoc] at b
    have c : 10 * P * N ≤ 32 * (N * r.hits - 10 * P * m) := by
      rw [Nat.mul_assoc 10, Nat.mul_assoc 10]
      omega
    have d := Nat.pow_le_pow_left c 2
    rw [Nat.mul_pow 32] at d
    exact d

theorem sumCharges (start : α) {N P m : Nat} (small : 160 * m ≤ N)
    (rows : List (Row α)) (valid : ∀ r ∈ rows, Valid P r) :
    (10 * P * N)^2 * (rows.map (miss start)).sum ≤ 1024 * (rows.map (square N P m)).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have one := rowCharge start small (valid r (by simp))
    have tail := ih fun y hy => valid y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add one tail

/-- A list of N rows, each with P predictions. 'mix' is the cleared
    one-sided second-moment estimate supplied by the direction distribution. -/
theorem shrink (start : α) {N P m : Nat} (positive : 0 < P) (nonempty : 0 < N)
    (small : 160 * m ≤ N) (rows : List (Row α)) (valid : ∀ r ∈ rows, Valid P r)
    (mix : 2^40 * (rows.map (square N P m)).sum ≤ (10 * P * N)^2 * m) :
    2^30 * (rows.map (miss start)).sum ≤ m := by
  have a := Nat.mul_le_mul_left (2^30) (sumCharges start small rows valid)
  apply Nat.le_of_mul_le_mul_left _
    (Nat.pow_pos (n := 2) (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 10) positive) nonempty))
  rw [Nat.mul_left_comm (2^30), ← Nat.mul_assoc (2^30) 1024] at a
  exact Nat.le_trans a mix

theorem recovered (E : Nat → Nat) {N r : Nat} (first : 2^16 * E 0 ≤ N)
    (step : ∀ i, 160 * E i ≤ N → 2^30 * E (i + 1) ≤ E i)
    (rounds : N < (2^30)^r) : E r = 0 := by
  have bound (i : Nat) : 160 * E i ≤ N ∧ (2^30)^i * E i ≤ N := by
    induction i with
    | zero => simp only [Nat.pow_zero, Nat.one_mul]; omega
    | succ i ih =>
      have h := step i ih.1
      constructor
      · omega
      · rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ h) ih.2
  have b := (bound r).2
  by_cases h : 0 < E r
  · have := Nat.le_mul_of_pos_right ((2^30)^r) h
    omega
  · omega

/-- Each rule depends on the indicated points and predicts zero when
    all of them are zero. The list of rules need not be the same at each x. -/
structure Rule (V α : Type) (zero : α) where
  points : List V
  predict : (V → α) → α
  preserves : ∀ g, (∀ y ∈ points, g y = zero) → predict g = zero

theorem allSame (z : α) (xs : List α) (hz : ∀ a ∈ xs, a = z) : vote z xs = z := by
  suffices ∀ score : α → Nat, best score z xs = z from this _
  intro score
  induction xs with
  | nil => rfl
  | cons a l ih =>
    have h := hz a (by simp)
    subst a
    simp only [best, Nat.lt_irrefl, ↓reduceIte]
    exact ih fun x hx => hz x (List.mem_cons_of_mem _ hx)

/-- Points at radius t still have the planted value after i updates if
    the planted region initially extended through radius i+t. -/
theorem planted {V : Type} (z : α) (rules : V → List (Rule V α z))
    (ball : Nat → V → Prop) (g : Nat → V → α) (r : Nat)
    (near : ∀ t x, ball t x → ∀ a ∈ rules x, ∀ y ∈ a.points, ball (t+1) y)
    (seed : ∀ t ≤ r, ∀ x, ball t x → g 0 x = z)
    (update : ∀ i x, g (i+1) x = vote z ((rules x).map fun a => a.predict (g i))) :
    ∀ i t, i + t ≤ r → ∀ x, ball t x → g i x = z := by
  intro i
  induction i with
  | zero => intro t h; exact seed t (by omega)
  | succ i ih =>
    intro t h x hx
    rw [update]
    apply allSame
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact a.preserves (g i) fun y hy => ih (t+1) (by omega) y (near t x hx a ha y hy)

theorem hiddenBall {q K r s size : Nat} (large : 2^46 ≤ q) (radius : K*r + 2 ≤ s)
    (growth : size ≤ (q^K)^r) : 11 * size * 2^52 < q^s := by
  have pos : 0 < q := by omega
  have tiny : 11 * 2^52 < q^2 := Nat.lt_of_lt_of_le
    (show 11 * 2^52 < ((2:Nat)^46)^2 by decide) (Nat.pow_le_pow_left large _)
  calc
    _ = size * (11 * 2^52) := by ac_rfl
    _ ≤ q^(K*r) * (11 * 2^52) := Nat.mul_le_mul_right _ (by rw [Nat.pow_mul]; exact growth)
    _ < q^(K*r) * q^2 := Nat.mul_lt_mul_of_pos_left tiny (Nat.pow_pos pos)
    _ = q^(K*r+2) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right pos radius

#print axioms bestScore
#print axioms disjointCount
#print axioms wrongVote
#print axioms initial
#print axioms rowCharge
#print axioms sumCharges
#print axioms shrink
#print axioms recovered
#print axioms allSame
#print axioms planted
#print axioms hiddenBall

end Decode184
