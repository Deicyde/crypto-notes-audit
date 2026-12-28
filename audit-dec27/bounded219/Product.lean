import Count

/-! Incidence and parity for a product. The two disjoint summands tag
the supporting rows of the factors by Sum.inl and Sum.inr. -/
namespace Audit219
open Finset

variable {X Y F H : Type} {p q : ℕ}

def productRows (r : X → Finset F) (s : Y → Finset H) (z : X × Y) : Finset (F ⊕ H) :=
  (r z.1).disjSum (s z.2)

def productParity (px : X → Bool) (py : Y → Bool) (z : X × Y) : Bool :=
  px z.1 ^^ py z.2

variable {r : X → Finset F} {s : Y → Finset H}

theorem product_injective (ir : Function.Injective r) (injS : Function.Injective s) :
    Function.Injective (productRows r s) := by
  intro z z' same
  have h : r z.1 = r z'.1 ∧ s z.2 = s z'.2 := disjSum_inj.mp same
  exact Prod.ext (ir h.1) (injS h.2)

theorem product_card (cr : ∀ x, (r x).card = p) (cs : ∀ y, (s y).card = q) (z : X × Y) :
    (productRows r s z).card = p + q := by
  rw [productRows, card_disjSum, cr, cs]

private theorem change_left {a b c : Bool} (h : a ≠ b) : (a ^^ c) ≠ (b ^^ c) := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem change_right {a b c : Bool} (h : a ≠ b) : (c ^^ a) ≠ (c ^^ b) := by
  cases a <;> cases b <;> cases c <;> simp_all

variable [DecidableEq F]

private theorem extra_row (ir : Function.Injective r) (cr : ∀ x, (r x).card = p)
    {x x' : X} (ne : x ≠ x') : p + 1 ≤ (r x ∪ r x').card := by
  by_contra! small
  have le : (r x ∪ r x').card ≤ p := by omega
  have left : r x = r x ∪ r x' := eq_of_subset_of_card_le subset_union_left (le.trans_eq (cr x).symm)
  have right : r x' = r x ∪ r x' := eq_of_subset_of_card_le subset_union_right (le.trans_eq (cr x').symm)
  exact ne (ir (left.trans right.symm))

variable [DecidableEq H]

theorem product_union_card (r : X → Finset F) (s : Y → Finset H) (x x' : X) (y y' : Y) :
    (productRows r s (x,y) ∪ productRows r s (x',y')).card =
      (r x ∪ r x').card + (s y ∪ s y').card := by
  have eq : productRows r s (x,y) ∪ productRows r s (x',y') =
      (r x ∪ r x').disjSum (s y ∪ s y') := by
    ext z
    cases z <;> simp [productRows]
  rw [eq, card_disjSum]

/-- Changing both coordinates would require at least two extra rows.
The one coordinate that changes must therefore reverse the parity. -/
theorem product_flip (ir : Function.Injective r) (injS : Function.Injective s)
    (cr : ∀ x, (r x).card = p) (cs : ∀ y, (s y).card = q)
    {px : X → Bool} {py : Y → Bool}
    (fx : ∀ x x', x ≠ x' → (r x ∪ r x').card ≤ p + 1 → px x ≠ px x')
    (fy : ∀ y y', y ≠ y' → (s y ∪ s y').card ≤ q + 1 → py y ≠ py y') :
    ∀ z z', z ≠ z' → (productRows r s z ∪ productRows r s z').card ≤ p + q + 1 →
      productParity px py z ≠ productParity px py z' := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ ne bound
  rw [product_union_card] at bound
  by_cases hx : x = x'
  · subst x'
    have hy : y ≠ y' := fun h => ne (by rw [h])
    rw [union_idempotent, cr] at bound
    exact change_right (c := px x) (fy y y' hy (by omega))
  by_cases hy : y = y'
  · subst y'
    rw [union_idempotent, cs] at bound
    exact change_left (c := py y) (fx x x' hx (by omega))
  have hr := extra_row ir cr hx
  have hs := extra_row injS cs hy
  omega

/-- An edge pairing in the first factor lifts independently over each
vertex of the second factor, preserving the one-extra-row bound. -/
theorem product_pair (cs : ∀ y, (s y).card = q) {x x' : X}
    (pair : (r x ∪ r x').card ≤ p + 1) (y : Y) :
    (productRows r s (x,y) ∪ productRows r s (x',y)).card ≤ p + q + 1 := by
  rw [product_union_card, union_idempotent, cs]
  omega

#print axioms product_injective
#print axioms product_card
#print axioms product_union_card
#print axioms product_flip
#print axioms product_pair
end Audit219
