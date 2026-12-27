import Std

/-!
Integer estimates for the prefix sums in Note 183. A key of capacity
c can account for at most L*M exceptional pairs. The integer weight
w majorizes t times the square root of c. All sums count list entries
with multiplicity.
-/

namespace Fibers183

private theorem mixed {a b x y R : Nat} (ha : a^2 ≤ R * x^2) (hb : b^2 ≤ R * y^2) :
    a*b ≤ R * (x*y) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (a*b)^2 = a^2 * b^2 := Nat.mul_pow ..
    _ ≤ (R * x^2) * (R * y^2) := Nat.mul_le_mul ha hb
    _ = (R * (x*y))^2 := by simp only [Nat.pow_two]; ac_rfl

private theorem add_bounds {a b x y R : Nat} (ha : a^2 ≤ R * x^2) (hb : b^2 ≤ R * y^2) :
    (a+b)^2 ≤ R * (x+y)^2 := by
  have hab := mixed ha hb
  have hba := mixed hb ha
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul] at ha hb ⊢
  omega

variable {α : Type}

/-- Squared aggregate bound, without rounding the common factor sqrt(L*M). -/
theorem aggregate (keys : List α) (u c w : α → Nat) (L M t : Nat)
    (small : ∀ s ∈ keys, u s ≤ c s ∧ u s ≤ L*M)
    (major : ∀ s ∈ keys, c s * t^2 ≤ (w s)^2) :
    ((keys.map u).sum * t)^2 ≤ L*M * (keys.map w).sum^2 := by
  induction keys with
  | nil => simp
  | cons a keys ih =>
    have ha := small a (by simp)
    have hw := major a (by simp)
    have head : (u a * t)^2 ≤ L*M * (w a)^2 := by
      calc
        (u a * t)^2 = (u a * u a) * t^2 := by rw [Nat.mul_pow, Nat.pow_two (u a)]
        _ ≤ (L*M * c a) * t^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul ha.2 ha.1)
        _ = L*M * (c a * t^2) := Nat.mul_assoc ..
        _ ≤ _ := Nat.mul_le_mul_left _ hw
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul]
    exact add_bounds head (ih (fun s hs => small s (by simp [hs]))
      (fun s hs => major s (by simp [hs])))

/-- All ordered d-tuples from an alphabet, preserving repeated entries. -/
def words (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | d+1 => alphabet.flatMap fun a => (words alphabet d).map (a :: ·)

def weight (f : α → Nat) (s : List α) : Nat := (s.map f).prod

private theorem extend_sum (alphabet : List α) (tails : List (List α)) (w : α → Nat) :
    ((alphabet.flatMap fun a => tails.map (a :: ·)).map (weight w)).sum =
      (alphabet.map w).sum * (tails.map (weight w)).sum := by
  have one (a : α) : ((tails.map (a :: ·)).map (weight w)).sum =
      w a * (tails.map (weight w)).sum := by
    induction tails with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
      rfl
  induction alphabet with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, one, ih,
      List.map_cons, List.sum_cons, Nat.add_mul]

/-- The sum of product weights factors into a power of the one-digit sum. -/
theorem words_sum (alphabet : List α) (d : Nat) (w : α → Nat) :
    ((words alphabet d).map (weight w)).sum = (alphabet.map w).sum ^ d := by
  induction d with
  | zero => simp [words, weight]
  | succ d ih =>
    rw [words, extend_sum, ih, Nat.pow_succ, Nat.mul_comm]

private theorem words_major (alphabet : List α) (d : Nat) (c w : α → Nat) (t : Nat)
    (major : ∀ a ∈ alphabet, c a * t^2 ≤ (w a)^2) :
    ∀ s ∈ words alphabet d, weight c s * (t^d)^2 ≤ (weight w s)^2 := by
  induction d with
  | zero => simp [words, weight]
  | succ d ih =>
    intro s hs
    rw [words] at hs
    obtain ⟨a, ha, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
    change c a * weight c b * (t^(d+1))^2 ≤ (w a * weight w b)^2
    rw [Nat.pow_succ t, Nat.mul_pow, Nat.mul_pow]
    calc
      _ = c a * t^2 * (weight c b * (t^d)^2) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (major a ha) (ih b hb)

/-- Fix both suffixes. Each key s is a vector of digit sums, so its
capacity is the product of the one-digit capacities. M bounds the
number of labels inside that key and L bounds a small fiber's size. -/
theorem prefix_bound (alphabet : List α) (d : Nat) (u : List α → Nat) (c w : α → Nat)
    (L M t : Nat)
    (small : ∀ s ∈ words alphabet d, u s ≤ weight c s ∧ u s ≤ L*M)
    (major : ∀ a ∈ alphabet, c a * t^2 ≤ (w a)^2) :
    (((words alphabet d).map u).sum * t^d)^2 ≤ L*M * ((alphabet.map w).sum^d)^2 := by
  have agg := aggregate (words alphabet d) u (weight c) (weight w) L M (t^d)
    small (words_major alphabet d c w t major)
  rw [words_sum] at agg
  exact agg

#print axioms aggregate
#print axioms words_sum
#print axioms prefix_bound

end Fibers183
