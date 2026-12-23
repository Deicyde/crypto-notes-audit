import Std

/-!
Standalone finite counting check for note 185. This does not import Mathlib.
Fix an original equation and all non-form random choices. Each position is an
original slot paired with a nonzero 8-bit corner. Each slot gets its own eight
forms. The samples below are the equally likely assignments of those forms.
We count both coincidences among replacements and matches between a
replacement and any original name, including one in another slot.
-/

namespace Collisions

set_option exponentiation.threshold 1024

abbrev Corner := {c : Fin 8 → Bool // ∃ k, c k = true}

-- Coefficient of the random form at slot i and coordinate k.
def reads (i : Nat) (c : Corner) (j : Nat) (k : Fin 8) : Bool :=
  if i = j then c.val k else false

-- Any two distinct output positions differ on some random form, including
-- when the two original slots have the very same variable name.
theorem different_form (i j : Nat) (c d : Corner) (ne : (i, c) ≠ (j, d)) :
    ∃ a k, reads i c a k ≠ reads j d a k := by
  by_cases h : i = j
  · subst j
    apply Classical.byContradiction
    intro bad
    exact ne (congrArg (fun z => (i, z)) (Subtype.ext (funext fun k => by
      have same : reads i c i k = reads i d i k := Classical.byContradiction fun ne => bad ⟨i, k, ne⟩
      simpa [reads] using same)))
  · obtain ⟨k, hk⟩ := c.property
    exact ⟨i, k, by simp [reads, hk, Ne.symm h]⟩

-- If all other forms are fixed, agreement of the two quadratic labels
-- determines the remaining form uniquely, by pointwise Boolean cancellation.
theorem one_possible_form {V : Type} (f g fixed target : V → Bool)
    (hf : ∀ x, (f x ^^ fixed x) = target x) (hg : ∀ x, (g x ^^ fixed x) = target x) :
    f = g := by
  funext x
  exact Bool.xor_left_inj.mp ((hf x).trans (hg x).symm)

-- Every nonzero corner has a fresh coefficient, even if original i and
-- original j have the same name or are the very same slot. The remaining
-- terms, including the original label at i, are absorbed into fixed.
theorem against_original {V : Type} (i j : Nat) (c : Corner)
    (original : Nat → V → Bool) (fixed : V → Bool) :
    ∃ k, reads i c i k = true ∧ ∀ f g : V → Bool,
      (∀ x, (f x ^^ fixed x) = original j x) →
      (∀ x, (g x ^^ fixed x) = original j x) → f = g := by
  obtain ⟨k, hk⟩ := c.property
  exact ⟨k, by simp [reads, hk], fun f g => one_possible_form f g fixed (original j)⟩

-- The original can be recovered from a scattered slot using three fixed
-- corners e₀, e₁ and e₀ + e₁. This is the identity on the Boolean labels.
-- It applies to each bit independently, including bits of the point.
def recover {V : Type} (a b c : V → Bool) : V → Bool := fun x => a x ^^ b x ^^ c x

theorem recover_original {V : Type} (p f g : V → Bool) :
    recover (fun x => p x ^^ f x) (fun x => p x ^^ g x)
      (fun x => p x ^^ (f x ^^ g x)) = p := by
  funext x
  dsimp only [recover]
  cases p x <;> cases f x <;> cases g x <;> decide

variable {A : Type}

theorem one_hit (xs : List A) (hit : A → Bool) (distinct : xs.Nodup)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, hit x → hit y → x = y) : xs.countP hit ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨outside, rest⟩ := List.nodup_cons.mp distinct
    rw [List.countP_cons]
    by_cases h : hit x
    · have no : xs.countP hit = 0 := List.countP_eq_zero.mpr fun y hy h' =>
        outside ((unique x (by simp) y (by simp [hy]) h h').symm ▸ hy)
      simp [h, no]
    · simpa [h] using ih rest fun u hu v hv => unique u (by simp [hu]) v (by simp [hv])

-- A fiber fixes all but one form. Each collision event can choose its own
-- partition of the samples. Independence between events is unnecessary.
def FiberBound (hit : A → Bool) (q : Nat) (xs : List A) : Prop :=
  xs.Nodup ∧ q ≤ xs.length ∧ ∀ x ∈ xs, ∀ y ∈ xs, hit x → hit y → x = y

theorem fiber_count (hit : A → Bool) (q : Nat) (buckets : List (List A))
    (h : ∀ xs ∈ buckets, FiberBound hit q xs) :
    buckets.flatten.countP hit * q ≤ buckets.flatten.length := by
  induction buckets with
  | nil => simp
  | cons xs buckets ih =>
    obtain ⟨nd, size, unique⟩ := h xs (by simp)
    have here := Nat.le_trans (Nat.mul_le_mul_right q (one_hit xs hit nd unique))
      (by simpa using size : 1 * q ≤ xs.length)
    rw [List.flatten_cons, List.countP_append, List.length_append, Nat.add_mul]
    exact Nat.add_le_add here (ih fun ys hy => h ys (by simp [hy]))

theorem union_two (xs : List A) (p q : A → Bool) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem union_count (samples : List A) (events : List (A → Bool)) (q : Nat)
    (fibers : ∀ hit ∈ events, ∃ bs : List (List A), bs.flatten.Perm samples ∧
      ∀ xs ∈ bs, FiberBound hit q xs) :
    samples.countP (fun x => events.any (fun hit => hit x)) * q ≤ events.length * samples.length := by
  induction events with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨bs, perm, h⟩ := fibers p (by simp)
    have first := fiber_count p q bs h
    rw [List.countP_eq_length_filter, (perm.filter p).length_eq, perm.length_eq,
      ← List.countP_eq_length_filter] at first
    have rest := ih fun hit hh => fibers hit (by simp [hh])
    simp only [List.any_cons, List.length_cons, Nat.succ_mul]
    refine Nat.le_trans (Nat.mul_le_mul_right q (union_two samples p (fun x => ps.any (fun hit => hit x)))) ?_
    rw [Nat.add_mul, Nat.add_comm]
    exact Nat.add_le_add rest first

-- The generator takes ε = g/2 = 2^(-64) and k = 5610. Clearing denominators
-- in k²/2 · (5/2^j) ≤ ε forces j ≥ 91, hence |F|⁴ ≥ 2^728.
theorem field_floor (j : Nat) (small : 5610^2 * 5 * 2^63 ≤ 2^j) :
    91 ≤ j ∧ 2^728 ≤ (2^(2*j))^4 := by
  have large : 91 ≤ j := by
    apply Classical.byContradiction
    intro h
    have h' := Nat.pow_le_pow_right (n := 2) (by decide) (show j ≤ 90 by omega)
    omega
  exact ⟨large, by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)⟩

-- Bound both types of event. We count positions even if two or more
-- of the original names coincide. There is no disjointness assumption.
theorem comparison_count :
    5610 * 5609 / 2 = 15733245 ∧ 5610 * 22 = 123420 ∧
    5610 * 5609 / 2 + 5610 * 22 = 15856665 ∧ 15856665 < 2^24 := by decide

-- Each event may use a different partition of the same finite sample space.
-- Counting the union once handles overlaps between the two kinds of event.
theorem repeated_rows (samples : List A) (pairs originals : List (A → Bool))
    (nonempty : 0 < samples.length)
    (new_new : pairs.length ≤ 5610 * 5609 / 2)
    (new_old : originals.length ≤ 5610 * 22)
    (fibers : ∀ hit ∈ pairs ++ originals, ∃ bs : List (List A), bs.flatten.Perm samples ∧
      ∀ xs ∈ bs, FiberBound hit (2^728) xs) :
    samples.countP (fun x => pairs.any (fun hit => hit x) ||
      originals.any (fun hit => hit x)) * 2^704 < samples.length := by
  have bounded := union_count samples (pairs ++ originals) (2^728) fibers
  have few : (pairs ++ originals).length < 2^24 := by
    rw [List.length_append]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add new_new new_old) (by decide)
  have le := Nat.lt_of_le_of_lt bounded (Nat.mul_lt_mul_of_pos_right few nonempty)
  rw [show 728 = 704 + 24 by decide, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_comm (2^24) samples.length] at le
  simp only [List.any_append] at le
  exact Nat.lt_of_mul_lt_mul_right le

-- The two possible costs at a single auxiliary vertex add to 2n.
theorem vertex_cost (n i w : Nat) (hi : i ≤ n) (hw : w ≤ n) :
    min (w + (n - i)) (n - w + i) ≤ n := by omega

theorem gadget_ceiling (n : Nat) (small : n ≤ 5610) : (n / 2 + 1) * n < 2^24 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (show n / 2 + 1 ≤ 2806 by omega) small) (by decide)

-- For fixed assignment the optimized gadget cost per bad row is below
-- 2²⁴, so even losing that contribution entirely costs < 2⁻⁶⁸⁰ per row.
theorem lost_cost (bad total lost : Nat) (rare : bad * 2^704 < total)
    (budget : lost ≤ bad * 2^24) : lost * 2^680 < total := by
  have bound := Nat.mul_le_mul_right (2^680) budget
  rw [Nat.mul_assoc, ← Nat.pow_add] at bound
  exact Nat.lt_of_le_of_lt bound rare

-- A 5610-position row has at most 2806 auxiliary vertices. Each
-- has n incidences to the variables and n more to the two anchors.
theorem incident_edges (n : Nat) (small : n ≤ 5610) :
    (n / 2 + 1) * (2*n) < 2^25 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (show n / 2 + 1 ≤ 2806 by omega)
    (show 2*n ≤ 2*5610 by omega)) (by decide)

-- The assignment need not be balanced here. For ANY original bisection,
-- deleting the incidences of every row hit by either event can destroy
-- at most all those edges. The premise 'noCase' clears denominators in
-- old ≥ b + total/2^65, where b = floor(total * honestCost).
-- The bound on b uses honestCost ≤ 2806 * 5610 + 1.
theorem deletion_preserves_gap (total bad b old new removed : Nat)
    (rare : bad * 2^704 < total) (budget : removed ≤ bad * 2^25)
    (loss : old ≤ new + removed)
    (noCase : b * 2^65 + total ≤ old * 2^65)
    (threshold : b ≤ total * (2806 * 5610 + 1)) :
    (2^89 + 1) * b < 2^89 * new := by
  have rescale := Nat.mul_le_mul_right (2^24) noCase
  have edges := Nat.mul_le_mul_right (2^89) budget
  rw [Nat.mul_assoc, ← Nat.pow_add] at edges
  have extra := Nat.mul_le_mul_left bad (Nat.pow_le_pow_right (n := 2) (by decide)
    (show 25 + 89 ≤ 704 by decide))
  omega

#print axioms different_form
#print axioms one_possible_form
#print axioms against_original
#print axioms recover_original
#print axioms comparison_count
#print axioms repeated_rows
#print axioms field_floor
#print axioms lost_cost
#print axioms incident_edges
#print axioms deletion_preserves_gap

end Collisions
