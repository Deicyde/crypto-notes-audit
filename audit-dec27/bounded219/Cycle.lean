import Count

/- Cyclic incidence for a (4k)-gon. The halves are consecutive arcs, each
   subdivided into k disjoint pairs of consecutive vertices. -/
namespace Audit219
open Finset

variable {k : ℕ}

def cycleIndex (x : Pattern k) : ℕ :=
  (if x.1 then 2 * k else 0) + 2 * x.2.1.val + (if x.2.2 then 1 else 0)

def cycleParity (x : Pattern k) : Bool := decide (cycleIndex x % 2 = 1)

def cycleRows (x : Pattern k) : Finset ℕ :=
  {cycleIndex x, (cycleIndex x + 1) % (4 * k)}

theorem cycleIndex_lt (x : Pattern k) : cycleIndex x < 4 * k := by
  rcases x with ⟨c, i, b⟩
  have := i.isLt
  cases c <;> cases b <;> simp [cycleIndex] <;> omega

theorem cycleIndex_injective : Function.Injective (cycleIndex (k := k)) := by
  rintro ⟨c, i, b⟩ ⟨d, j, e⟩ h
  have hi := i.isLt
  have hj := j.isLt
  cases c <;> cases d <;> cases b <;> cases e <;>
    simp [cycleIndex, Fin.ext_iff] at h ⊢ <;> omega

theorem cycleIndex_surjective (r : ℕ) (hr : r < 4 * k) :
    ∃ x : Pattern k, cycleIndex x = r := by
  by_cases first : r < 2 * k
  · let i : Fin k := ⟨r / 2, by omega⟩
    by_cases odd : r % 2 = 1
    · exact ⟨(false, i, true), by simp [cycleIndex, i]; omega⟩
    · exact ⟨(false, i, false), by simp [cycleIndex, i]; omega⟩
  · let i : Fin k := ⟨(r - 2 * k) / 2, by omega⟩
    by_cases odd : r % 2 = 1
    · exact ⟨(true, i, true), by simp [cycleIndex, i]; omega⟩
    · exact ⟨(true, i, false), by simp [cycleIndex, i]; omega⟩

private theorem cycle_step (x : Pattern k) :
    ((cycleIndex x + 1) % (4 * k) = cycleIndex x + 1 ∧ cycleIndex x + 1 < 4 * k) ∨
    ((cycleIndex x + 1) % (4 * k) = 0 ∧ cycleIndex x + 1 = 4 * k) := by
  rcases (Nat.succ_le_of_lt (cycleIndex_lt x)).lt_or_eq with h | h
  · exact .inl ⟨Nat.mod_eq_of_lt h, h⟩
  · exact .inr ⟨by rw [show cycleIndex x + 1 = 4 * k from h, Nat.mod_self], h⟩

theorem cycleRows_card (x : Pattern k) : (cycleRows x).card = 2 := by
  have step := cycle_step x
  have ne : cycleIndex x ≠ (cycleIndex x + 1) % (4 * k) := by omega
  simp [cycleRows, ne]

/-- Distinct vertices of equal parity have four different incident rows.
    The step from 4k−1 back to 0 is included. -/
theorem cycle_flip (x y : Pattern k) (ne : x ≠ y)
    (few : (cycleRows x ∪ cycleRows y).card ≤ 3) : cycleParity x ≠ cycleParity y := by
  intro eq
  have same : cycleIndex x % 2 = 1 ↔ cycleIndex y % 2 = 1 := by
    simpa only [cycleParity, decide_eq_decide] using eq
  have diff : cycleIndex x ≠ cycleIndex y := fun h => ne (cycleIndex_injective h)
  have left := cycle_step x
  have right := cycle_step y
  have apart : Disjoint (cycleRows x) (cycleRows y) := by
    refine disjoint_left.mpr ?_
    intro r hx hy
    simp only [cycleRows, mem_insert, mem_singleton] at hx hy
    omega
  rw [card_union_of_disjoint apart, cycleRows_card, cycleRows_card] at few
  omega

theorem cycle_shared (c : Bool) (i : Fin k) :
    ∃ r, r ∈ cycleRows (c, i, false) ∧ r ∈ cycleRows (c, i, true) := by
  have step : cycleIndex (c, i, false) + 1 = cycleIndex (c, i, true) := by
    simp [cycleIndex]
  refine ⟨cycleIndex (c, i, true), ?_, mem_insert_self _ _⟩
  refine mem_insert.mpr (.inr (mem_singleton.mpr ?_))
  rw [step, Nat.mod_eq_of_lt (cycleIndex_lt (c, i, true))]

theorem cycle_pairs (c : Bool) (i : Fin k) : (pairRows cycleRows c i).card ≤ 3 := by
  obtain ⟨r, ha, hb⟩ := cycle_shared c i
  have overlap : 0 < (cycleRows (c, i, false) ∩ cycleRows (c, i, true)).card :=
    card_pos.mpr ⟨r, mem_inter.mpr ⟨ha, hb⟩⟩
  have total := card_union_add_card_inter (cycleRows (c, i, false)) (cycleRows (c, i, true))
  rw [cycleRows_card, cycleRows_card] at total
  unfold pairRows
  omega

/-- The least uniform number of three-row slots on the two sides is k. -/
theorem cycle_exact_budget (k : ℕ) [NeZero k] :
    IsLeast {n : ℕ | ∃ a b' : Pattern k → Fin n → Finset ℕ,
      (∀ y i, (a y i).card ≤ 3) ∧ (∀ x i, (b' x i).card ≤ 3) ∧ Allocation cycleRows a b'} k :=
  exact_budget (p := 2) cycleRows cycleParity cycle_flip cycle_pairs

#print axioms cycleIndex_lt
#print axioms cycleIndex_injective
#print axioms cycleIndex_surjective
#print axioms cycleRows_card
#print axioms cycle_flip
#print axioms cycle_shared
#print axioms cycle_pairs
#print axioms cycle_exact_budget
end Audit219
