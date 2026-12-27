import Std

namespace Audit187

/-- A nondecreasing number K n of slots, with possible gaps between blocks. -/
def Pos (K : Nat → Nat) (n i : Nat) := n * K n + i

theorem ordered {K : Nat → Nat} (mon : ∀ a b, a ≤ b → K a ≤ K b)
    {n m i j : Nat} (lt : n < m) (ok : i < K n) : Pos K n i < Pos K m j := by
  unfold Pos
  have h := Nat.mul_le_mul (show n+1 ≤ m by omega) (mon _ _ (by omega : n ≤ m))
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem unambiguous {K : Nat → Nat} (mon : ∀ a b, a ≤ b → K a ≤ K b)
    {n m i j : Nat} (ok : i < K n) (ok' : j < K m) (e : Pos K n i = Pos K m j) :
    n = m ∧ i = j := by
  have a : ¬ n < m := fun h => Nat.ne_of_lt (ordered (j := j) mon h ok) e
  have b : ¬ m < n := fun h => Nat.ne_of_lt (ordered (j := i) mon h ok') e.symm
  have nm : n = m := by omega
  subst m
  unfold Pos at e
  omega

/-- A nondecreasing unbounded link with increments at most one reaches each
    larger code position, without lowering the original worst-case length. -/
theorem reaches (link : Nat → Nat) (step : ∀ n, link (n+1) ≤ link n + 1)
    (div : ∀ m, ∃ n, m ≤ link n) (mon : ∀ a b, a ≤ b → link a ≤ link b)
    (N m : Nat) (ge : link N ≤ m) : ∃ M, N ≤ M ∧ link M = m := by
  obtain ⟨h, hh⟩ := div m
  have endpt : m ≤ link (N+h) := Nat.le_trans hh (mon h _ (by omega))
  clear hh
  induction h with
  | zero => exact ⟨N, Nat.le_refl _, Nat.le_antisymm ge endpt⟩
  | succ h ih =>
    by_cases e : m ≤ link (N+h)
    · exact ih e
    · have t := step (N+h)
      rw [← Nat.add_assoc] at endpt
      exact ⟨N+h+1, by omega, by omega⟩

/-- Signed advantage counts with a common denominator per component.
    Missed planted positions contribute exactly the baseline, regardless
    of whether the short program's original advantage was positive. -/
theorem signed (small base inside outside : Int) :
    (inside*small + outside*base) - (inside+outside)*base =
    inside*(small-base) := by grind

/-- Three ordered indices are retained with probability at least
    (n/(2m))³ when n≥4. This also bounds the ratio for unordered triples. -/
theorem dilution {n m : Nat} (big : 4 ≤ n) :
    n^3 * (m*(m-1)*(m-2)) ≤ (2*m)^3 * (n*(n-1)*(n-2)) := by
  have right : n^3 ≤ (2*n)*(2*(n-1))*(2*(n-2)) := by
    rw [show n^3 = n*n*n by grind]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have left : m*(m-1)*(m-2) ≤ m*m*m :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) (by omega)) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul right left) (by apply Nat.le_of_eq; grind)

/-- One cutoff applies to all slots, even when their number grows.
    `linked N i` is the padded length used for slot i at worst-case
    size N. `wins` can already quantify over all input instances. -/
theorem common_cutoff (eligible : Nat → Nat → Prop) (linked : Nat → Nat → Nat)
    (fires : Nat → Nat → Prop) (combined wins finalWin : Nat → Prop)
    (larger : ∀ N i, eligible N i → N ≤ linked N i)
    (before : ∃ s, ∀ N ≥ s, ∀ i, eligible N i → fires N i → combined (linked N i))
    (main : ∃ s, ∀ M ≥ s, combined M → wins M)
    (after : ∃ s, ∀ N ≥ s, ∀ i, eligible N i → wins (linked N i) → finalWin N) :
    ∃ s, ∀ N ≥ s, ∀ i, eligible N i → fires N i → finalWin N := by
  obtain ⟨a,ha⟩ := before
  obtain ⟨b,hb⟩ := main
  obtain ⟨c,hc⟩ := after
  refine ⟨max a (max b c), fun N h i d fire => ?_⟩
  have l := larger N i d
  exact hc N (by omega) i d (hb _ (by omega) (ha N (by omega) i d fire))

/-- Conditional on the data that are kept, one missing summand makes
    the target uniform. Translation by the fixed partial sum permutes
    the possible values of the missing summand. -/
theorem translate {G : Type} (plus minus : G → G → G)
    (cancel : ∀ x y, plus x (minus y x) = y)
    (undo : ∀ x z, minus (plus x z) x = z)
    (x y : G) : ∃ z, plus x z = y ∧ ∀ t, plus x t = y → t = z := by
  refine ⟨minus y x, cancel _ _, fun t ht => ?_⟩
  rw [← ht, undo]

/-- Forcing the last summand to give zero commutes with a quotient. -/
theorem force {G H : Type} (plus : G → G → G) (neg : G → G) (map : G → H)
    (add : H → H → H) (inv : H → H)
    (preserve : ∀ a b, map (plus a b) = add (map a) (map b))
    (inverse : ∀ a, map (neg a) = inv (map a)) (a b : G) :
    map (neg (plus a b)) = inv (add (map a) (map b)) := by rw [inverse, preserve]

#print axioms translate
#print axioms force
#print axioms ordered
#print axioms unambiguous
#print axioms reaches
#print axioms signed
#print axioms dilution
#print axioms common_cutoff

end Audit187
