import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/- The algebraic counting step for the example in Exchange.md.
   The projection that erases the first coordinate has kernel {0,1} in the chosen field basis. -/
namespace ExchangeCheck

variable {F E : Type*} [Field F] [AddCommGroup E]

private theorem two (d v : F) (hd : d ≠ 0) (h3 : (3 : F) ≠ 0)
    (s : Finset F) (hs : ∀ x ∈ s, (x+d)^3 - x^3 = v) : s.card ≤ 2 := by
  classical
  by_cases h : s.Nonempty
  · obtain ⟨y,hy⟩ := h
    have sub : s ⊆ ({y, -y-d} : Finset F) := by
      intro x hx
      have hzero : (3 : F) * d * ((x-y)*(x+y+d)) = 0 := by
        calc
          _ = ((x+d)^3 - x^3) - ((y+d)^3 - y^3) := by ring
          _ = 0 := by rw [hs x hx, hs y hy, sub_self]
      have hp := (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero h3 hd)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp hp with hxy | hxy
      · exact Or.inl (sub_eq_zero.mp hxy)
      · right
        calc
          x = (x+y+d) - y - d := by ring
          _ = -y-d := by rw [hxy, zero_sub]
    exact (Finset.card_le_card sub).trans
      ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

/-- The projected cubic plus any additive term. Constants cancel from differences. -/
theorem four (d : F) (hd : d ≠ 0) (h3 : (3 : F) ≠ 0)
    (π L : F →+ E) (hk : ∀ u, π u = 0 → u = 0 ∨ u = 1)
    (v : E) (s : Finset F)
    (hs : ∀ x ∈ s, (π ((x+d)^3) + L (x+d)) - (π (x^3) + L x) = v) :
    s.card ≤ 4 := by
  classical
  by_cases h : s.Nonempty
  · obtain ⟨y,hy⟩ := h
    let f (x : F) := (x+d)^3 - x^3
    have hf (x) (hx : x ∈ s) : π (f x) + L d = v := by
      rw [← hs x hx]
      simp only [f, map_sub, map_add L]
      abel
    let slice (t : F) := s.filter fun x => f x = t
    have bound (t : F) : (slice t).card ≤ 2 :=
      two d t hd h3 _ fun x hx => (Finset.mem_filter.mp hx).2
    have sub : s ⊆ slice (f y) ∪ slice (1+f y) := by
      intro x hx
      have he : π (f x - f y) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact add_right_cancel ((hf x hx).trans (hf y hy).symm)
      simp only [slice, Finset.mem_union, Finset.mem_filter, hx, true_and]
      rcases hk _ he with e | e
      · exact Or.inl (sub_eq_zero.mp e)
      · exact Or.inr (sub_eq_iff_eq_add.mp e)
    exact (Finset.card_le_card sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (bound _) (bound _)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

#print axioms four
end ExchangeCheck
