import Std

/- Pure integer checks for the sampling and rounding arguments in Note 201. -/
namespace Audit201

/-- Given an edge on the first two sampled positions, either slot has D−1
    other neighbors in the remaining V−2 positions. Clear denominators in
    the conditional probability difference from D/(V−1). -/
theorem overlap (V D : Int) :
    (D - 1) * (V - 1) - D * (V - 2) = -(V - 1 - D) := by grind

/-- Deleting two adjacent vertices removes 4D−2 oriented edges. -/
theorem disjoint (V D : Int) :
    (V * D - 4 * D + 2) * (V - 1) - D * (V - 2) * (V - 3) = 2 * (V - 1 - D) := by
  grind

/-- The variance factor after summing covariances over the other pairs.
    The common denominator is (V−2)(V−3). -/
theorem variance (V m : Int) :
    (V - 2) * (V - 3) - 2 * (m - 2) * (V - 3) + (m - 2) * (m - 3) =
      (V - m) * (V - m - 1) := by grind

theorem variance_le (V m : Nat) (hm : 2 ≤ m) :
    (V - m) * (V - m - 1) ≤ (V - 2) * (V - 3) :=
  Nat.mul_le_mul (by omega) (by omega)

/-- An unordered pair count, its replacement and the unnormalized coefficient
    of this column in one dual row. -/
structure Change where
  before : Nat
  after : Nat
  coeff : Int

def mass (f : Change → Nat) (xs : List Change) := (xs.map f).sum

def score (f : Change → Nat) (xs : List Change) : Int :=
  (xs.map fun x => x.coeff * (f x : Int)).sum

def updated (c : Nat) (xs : List Change) :=
  c + mass Change.before xs - mass Change.after xs

theorem preserve (xs : List Change) (c : Nat) (hc : mass Change.after xs ≤ c) :
    updated c xs + mass Change.after xs = c + mass Change.before xs := by
  unfold updated
  omega

theorem retain (xs : List Change) (c : Nat) (hc : mass Change.after xs < c) :
    0 < updated c xs := by
  unfold updated
  omega

theorem bounded (f : Change → Nat) (B : Nat) (xs : List Change)
    (h : ∀ x ∈ xs, x.coeff.natAbs ≤ B) :
    (score f xs).natAbs ≤ B * mass f xs := by
  induction xs with
  | nil => simp [score, mass]
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx := ih fun x hx => h x (by simp [hx])
    have hy : (a.coeff * (f a : Int)).natAbs ≤ B * f a := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ ha
    simp only [score, mass, List.map_cons, List.sum_cons, Nat.mul_add] at hx ⊢
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hy hx)

/-- The pivot at the middle distance absorbs the entire count difference. -/
theorem loss (B c : Nat) (k : Int) (xs : List Change) (hk : k.natAbs ≤ B)
    (h : ∀ x ∈ xs, x.coeff.natAbs ≤ B) (hc : mass Change.after xs ≤ c) :
    (score Change.after xs + k * (updated c xs : Int) -
      (score Change.before xs + k * c)).natAbs ≤
      2 * (B * (mass Change.after xs + mass Change.before xs)) := by
  have he := preserve xs c hc
  have hp : ((updated c xs : Int) - c).natAbs ≤ mass Change.after xs + mass Change.before xs := by
    omega
  have hpk := Nat.mul_le_mul hk hp
  rw [← Int.natAbs_mul] at hpk
  have hs := Nat.le_trans (Int.natAbs_sub_le _ _)
    (Nat.add_le_add (bounded Change.after B xs h) (bounded Change.before B xs h))
  rw [← Nat.mul_add] at hs
  rw [show score Change.after xs + k * (updated c xs : Int) -
      (score Change.before xs + k * c) =
      score Change.after xs - score Change.before xs + k * ((updated c xs : Int) - c) by grind]
  rw [Nat.two_mul]
  exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hs hpk)

/-- 'fixed' includes the diagonal mB and twice all unaffected column scores.
    Half a row of slack before replacement leaves at least a quarter after. -/
theorem slack (B c m : Nat) (k fixed : Int) (xs : List Change) (hk : k.natAbs ≤ B)
    (h : ∀ x ∈ xs, x.coeff.natAbs ≤ B) (hc : mass Change.after xs ≤ c)
    (small : 16 * (mass Change.after xs + mass Change.before xs) ≤ m)
    (initial : ((B * m : Nat) : Int) ≤ 2 * (fixed + 2 * (score Change.before xs + k * c))) :
    ((B * m : Nat) : Int) ≤ 4 * (fixed + 2 * (score Change.after xs + k * (updated c xs : Int))) := by
  have hl := loss B c k xs hk h hc
  have hs := Nat.mul_le_mul_left B small
  rw [Nat.mul_left_comm B 16] at hs
  omega

/-- If both counts lie within 1/s of the same rational mean a/b in relative
    terms, the new one lies within 4/s of the original, in both directions. -/
theorem relative (x y a b s : Int) (hs : 2 ≤ s) (ha : 0 ≤ a) (hb : 0 < b)
    (hx : (s - 1) * a ≤ s * (b * x)) (hx' : s * (b * x) ≤ (s + 1) * a)
    (hy : (s - 1) * a ≤ s * (b * y)) (hy' : s * (b * y) ≤ (s + 1) * a) :
    s * (y - x) ≤ 4 * x ∧ s * (x - y) ≤ 4 * x := by
  have h := Int.mul_nonneg (show 0 ≤ s - 2 by omega) ha
  simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at h hx hx' hy hy'
  have low : a ≤ 2 * (b * x) := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < s by omega)
    rw [Int.mul_left_comm s 2]
    omega
  constructor
  · apply Int.le_of_mul_le_mul_left _ hb
    rw [Int.mul_left_comm b s, Int.mul_sub b, Int.mul_sub, Int.mul_left_comm b 4]
    omega
  · apply Int.le_of_mul_le_mul_left _ hb
    rw [Int.mul_left_comm b s, Int.mul_sub b, Int.mul_sub, Int.mul_left_comm b 4]
    omega

/-- If the erased bins represented e unordered pairs, some change of at
    least e / surviving is necessary to recover the original size.
    Here a/b bounds all relative changes on surviving bins. -/
theorem necessary (e a b : Nat) (xs : List Change)
    (total : mass Change.after xs = mass Change.before xs + e)
    (cap : ∀ x ∈ xs, b * x.after ≤ b * x.before + a * x.before) :
    b * e ≤ a * mass Change.before xs := by
  have h : b * mass Change.after xs ≤ b * mass Change.before xs + a * mass Change.before xs := by
    clear total
    induction xs with
    | nil => simp [mass]
    | cons z zs ih =>
      have hz := cap z (by simp)
      have ht := ih fun x hx => cap x (by simp [hx])
      simp only [mass, List.map_cons, List.sum_cons, Nat.mul_add] at ht ⊢
      omega
  rw [total, Nat.mul_add] at h
  omega

/-- Can e erased pairs be placed into the listed surviving bins with only
    increases, each within the fractional budget a / b? -/
def CanAdd (a b : Nat) : List Nat → Nat → Prop
  | [], e => e = 0
  | x :: xs, e => ∃ z ≤ e, b * z ≤ a * x ∧ CanAdd a b xs (e - z)

def capacity (a b : Nat) (xs : List Nat) := (xs.map fun x => a * x / b).sum

theorem add_iff (a b : Nat) (hb : 0 < b) (xs : List Nat) (e : Nat) :
    CanAdd a b xs e ↔ e ≤ capacity a b xs := by
  induction xs generalizing e with
  | nil => simp [CanAdd, capacity]
  | cons x xs ih =>
    rw [CanAdd, show capacity a b (x :: xs) = a * x / b + capacity a b xs by simp [capacity]]
    constructor
    · rintro ⟨z, _, hz, rest⟩
      have hz' := (Nat.le_div_iff_mul_le hb).mpr (show z * b ≤ a * x by rwa [Nat.mul_comm])
      have hrest := (ih _).mp rest
      omega
    · intro he
      let z := min e (a * x / b)
      refine ⟨z, Nat.min_le_left _ _, ?_, (ih _).mpr ?_⟩
      · rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hb).mp (Nat.min_le_right _ _)
      · unfold z
        omega

theorem floor_budget (a b : Nat) (hb : 0 < b) (xs : List Nat) :
    a * xs.sum ≤ b * capacity a b xs + b * xs.length := by
  induction xs with
  | nil => simp [capacity]
  | cons x xs ih =>
    have h := Nat.lt_mul_div_succ (a*x) hb
    rw [Nat.mul_succ] at h
    rw [show capacity a b (x :: xs) = a * x / b + capacity a b xs by simp [capacity]]
    rw [List.sum_cons, Nat.mul_add, Nat.mul_add, List.length_cons, Nat.mul_succ]
    omega

theorem fill (xs : List Nat) (e : Nat) (h : 0 < xs.sum) :
    CanAdd (e + xs.length) xs.sum xs e := by
  apply (add_iff _ _ h _ _).mpr
  have t := floor_budget (e + xs.length) _ h xs
  rw [Nat.add_mul, Nat.mul_comm e, Nat.mul_comm xs.length] at t
  exact Nat.le_of_mul_le_mul_left (by omega) h

/-- Counts in xs are separate lists of removals and insertions stored in
    two fields. The unchanged part, including the diagonal, is in base. -/
theorem replace_equal (B e : Nat) (base : Int) (xs : List Change)
    (h : ∀ x ∈ xs, x.coeff.natAbs ≤ B)
    (h₁ : mass Change.before xs = e) (h₂ : mass Change.after xs = e)
    (initial : 4 * ((B * e : Nat) : Int) ≤ base + 2 * score Change.before xs) :
    0 ≤ base + 2 * score Change.after xs := by
  have a := bounded Change.before B xs h
  have b := bounded Change.after B xs h
  rw [h₁] at a
  rw [h₂] at b
  omega

end Audit201

#print axioms Audit201.overlap
#print axioms Audit201.disjoint
#print axioms Audit201.variance
#print axioms Audit201.variance_le
#print axioms Audit201.preserve
#print axioms Audit201.retain
#print axioms Audit201.bounded
#print axioms Audit201.loss
#print axioms Audit201.slack
#print axioms Audit201.relative
#print axioms Audit201.necessary
#print axioms Audit201.add_iff
#print axioms Audit201.floor_budget
#print axioms Audit201.fill
#print axioms Audit201.replace_equal
