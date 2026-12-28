import Majority.Background.FormulaSize

/-! Exact De Morgan leaf counts at the endpoints of the modulus range.
An accepted input separated from a one-bit neighbour forces the literal
whose sign agrees with the accepted input. -/
namespace Audit151
open Complexity Majority Finset

variable {n : ℕ}

def signs : DeMorganFormula (Fin n) → Finset (Fin n × Bool)
  | .const _ => ∅
  | .lit i b => {(i, b)}
  | .and F G | .or F G => signs F ∪ signs G

theorem signs_le (F : DeMorganFormula (Fin n)) : (signs F).card ≤ F.size := by
  induction F with
  | const b => simp [signs, DeMorganFormula.size]
  | lit i b => simp [signs, DeMorganFormula.size]
  | and F G hF hG | or F G hF hG =>
    exact (card_union_le (signs F) (signs G)).trans (Nat.add_le_add hF hG)

theorem unchanged (F : DeMorganFormula (Fin n)) {i : Fin n} {x y : Fin n → Bool}
    (agree : ∀ j, j ≠ i → x j = y j) (miss : (i, x i) ∉ signs F)
    (yes : F.eval x = true) : F.eval y = true := by
  induction F with
  | const b => exact yes
  | lit j b =>
    simp only [DeMorganFormula.eval, beq_iff_eq] at yes ⊢
    have ne : j ≠ i := by
      rintro rfl
      exact miss (by simp [signs, yes])
    exact (agree _ ne).symm.trans yes
  | and F G hF hG =>
    simp only [signs, mem_union, not_or] at miss
    simp only [DeMorganFormula.eval, Bool.and_eq_true_iff] at yes ⊢
    exact ⟨hF miss.1 yes.1, hG miss.2 yes.2⟩
  | or F G hF hG =>
    simp only [signs, mem_union, not_or] at miss
    simp only [DeMorganFormula.eval, Bool.or_eq_true_iff] at yes ⊢
    exact yes.imp (hF miss.1) (hG miss.2)

/-- A change from true to false along the bit i forces the sign
of that bit at the true endpoint. Different signs can use different
witness inputs. -/
def Forces (f : BoolFn (Fin n)) (i : Fin n) (b : Bool) : Prop :=
  ∃ x y : Fin n → Bool, x i = b ∧ (∀ j, j ≠ i → x j = y j) ∧ f x = true ∧ f y ≠ true

theorem charged_le (f : BoolFn (Fin n)) (s : Finset Bool)
    (test : ∀ (i : Fin n) (b : Bool), b ∈ s → Forces f i b) :
    n * s.card ≤ L f := by
  obtain ⟨F, eval, size⟩ := exists_smallest_formula f
  have sub : (univ : Finset (Fin n)) ×ˢ s ⊆ signs F := by
    rintro ⟨i, b⟩ h
    obtain ⟨x, y, rfl, agree, yes, no⟩ := test i b (mem_product.1 h).2
    by_contra miss
    apply no
    rw [← eval] at yes ⊢
    exact unchanged F agree miss yes
  simpa only [card_product, card_univ, Fintype.card_fin, size] using
    (card_le_card sub).trans (signs_le F)

def marked (S : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ S)

theorem ones_marked (S : Finset (Fin n)) : ones (marked S) = S.card := by
  rw [ones_eq_card]
  congr 1
  ext i
  simp [marked]

theorem negative_sign {q : ℕ} (i : Fin n) (hq : 2 ≤ q) : Forces (divisible n q) i false := by
  refine ⟨marked ∅, marked {i}, by simp [marked], ?_, ?_, ?_⟩
  · intro j hj
    simp [marked, hj]
  · simp [divisible, ones_marked]
  · rw [divisible, ne_eq, decide_eq_true_iff, ones_marked, card_singleton]
    exact fun h => (Nat.not_le_of_lt (show 1 < q from hq)) (Nat.le_of_dvd one_pos h)

theorem positive_sign {q : ℕ} (i : Fin n) (hq : 2 ≤ q) (le : q ≤ n) :
    Forces (divisible n q) i true := by
  obtain ⟨S, sub, card⟩ := exists_superset_card_eq (s := ({i} : Finset (Fin n))) (n := q)
    (by simp; omega) (by simpa using le)
  have hi := sub (mem_singleton_self i)
  refine ⟨marked S, marked (S.erase i), by simp [marked, hi], ?_, ?_, ?_⟩
  · intro j hj
    simp [marked, hj]
  · simp [divisible, ones_marked, card]
  · rw [divisible, ne_eq, decide_eq_true_iff, ones_marked, card_erase_of_mem hi, card]
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < q - 1) hd
    omega

theorem L_divisible_lower (n q : ℕ) (hq : 2 ≤ q) (le : q ≤ n) :
    2 * n ≤ L (divisible n q) := by
  have h := charged_le (divisible n q) univ (by
    intro i b _
    cases b
    · exact negative_sign i hq
    · exact positive_sign i hq le)
  simpa [Nat.mul_comm] using h

theorem uniform_formula (n : ℕ) (b : Bool) :
    ∃ F : DeMorganFormula (Fin n), F.size = n ∧
      ∀ x, F.eval x = true ↔ ∀ i, x i = b := by
  have build (s : Finset (Fin n)) :
      ∃ F : DeMorganFormula (Fin n), F.size = s.card ∧
        ∀ x, F.eval x = true ↔ ∀ i ∈ s, x i = b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.const true, rfl, fun _ => by simp [DeMorganFormula.eval]⟩
    | @insert i s hi ih =>
      obtain ⟨F, size, eval⟩ := ih
      refine ⟨.and (.lit i b) F, ?_, fun x => ?_⟩
      · simp [DeMorganFormula.size, size, hi, Nat.add_comm]
      · simp only [DeMorganFormula.eval, Bool.and_eq_true_iff, beq_iff_eq, eval, forall_mem_insert]
  simpa using build univ

theorem at_zero (x : Fin n → Bool) : ones x = 0 ↔ ∀ i, x i = false := by
  rw [ones_eq_card, card_filter_eq_zero_iff]
  simp

theorem at_top (x : Fin n → Bool) : ones x = n ↔ ∀ i, x i = true := by
  rw [ones_eq_card]
  simpa only [mem_univ, forall_true_left, card_univ, Fintype.card_fin] using
    (card_filter_eq_iff (s := univ) (p := fun i => x i = true))

theorem bounded (x : Fin n → Bool) : ones x ≤ n := by
  rw [ones_eq_card]
  exact (card_filter_le _ _).trans_eq (by simp)

theorem endpoints (x : Fin n → Bool) :
    divisible n n x = true ↔ (∀ i, x i = false) ∨ (∀ i, x i = true) := by
  rw [divisible, decide_eq_true_iff, ← at_zero, ← at_top]
  constructor
  · intro h
    by_cases z : ones x = 0
    · exact .inl z
    · exact .inr (le_antisymm (bounded x) (Nat.le_of_dvd (Nat.pos_of_ne_zero z) h))
  · rintro (zero | full)
    · simp [zero]
    · simp [full]

theorem above {q : ℕ} (hq : n < q) (x : Fin n → Bool) :
    divisible n q x = true ↔ ∀ i, x i = false := by
  rw [divisible, decide_eq_true_iff, ← at_zero]
  constructor
  · intro h
    by_contra ne
    exact (not_le_of_gt hq) ((Nat.le_of_dvd (Nat.pos_of_ne_zero ne) h).trans (bounded x))
  · intro z
    simp [z]

theorem L_divisible_self (n : ℕ) (hn : 2 ≤ n) : L (divisible n n) = 2 * n := by
  apply le_antisymm
  · obtain ⟨F, hF, eF⟩ := uniform_formula n false
    obtain ⟨G, hG, eG⟩ := uniform_formula n true
    have eq : (.or F G : DeMorganFormula (Fin n)).eval = divisible n n := by
      funext x
      rw [Bool.eq_iff_iff, endpoints, DeMorganFormula.eval, Bool.or_eq_true_iff, eF, eG]
    rw [← eq]
    simpa only [DeMorganFormula.size, hF, hG, two_mul] using L_le_size (.or F G)
  · exact L_divisible_lower n n hn le_rfl

theorem L_divisible_gt (n q : ℕ) (hq : n < q) : L (divisible n q) = n := by
  apply le_antisymm
  · obtain ⟨F, hF, eF⟩ := uniform_formula n false
    have eq : F.eval = divisible n q := funext fun x =>
      Bool.eq_iff_iff.2 ((eF x).trans (above hq x).symm)
    rw [← eq]
    exact (L_le_size F).trans_eq hF
  · have h := charged_le (divisible n q) {false} (by
      intro i b hb
      obtain rfl := mem_singleton.mp hb
      exact negative_sign i (by have := i.isLt; omega))
    simpa using h

#print axioms signs_le
#print axioms unchanged
#print axioms charged_le
#print axioms negative_sign
#print axioms positive_sign
#print axioms L_divisible_lower
#print axioms uniform_formula
#print axioms endpoints
#print axioms above
#print axioms L_divisible_self
#print axioms L_divisible_gt
end Audit151
