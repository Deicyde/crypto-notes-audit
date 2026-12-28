import Mathlib

/- Capacity of the middle layer. The same argument applies to products
   of even polygons and segments. A vertex in the fibre has p incident
   facets. Two different vertices sharing p−1 are adjacent, hence have
   opposite parity. The rows of a collapsed fibre have rank p+1. -/
namespace Audit219
open Finset
variable {X F : Type} [Fintype X] [DecidableEq X] [DecidableEq F] {p b : ℕ}

def sees (rows : X → Finset F) (block : Finset F) : Finset X :=
  univ.filter fun x => rows x ⊆ block

theorem at_most_two (rows : X → Finset F) (parity : X → Bool)
    (flip : ∀ x y, x ≠ y → (rows x ∪ rows y).card ≤ p + 1 → parity x ≠ parity y)
    (block : Finset F) (cap : block.card ≤ p + 1) : (sees rows block).card ≤ 2 := by
  have inj : Set.InjOn parity (sees rows block) := by
    intro x hx y hy same
    by_contra ne
    have sub := union_subset (mem_filter.mp hx).2 (mem_filter.mp hy).2
    exact flip x y ne ((card_le_card sub).trans cap) same
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans (by simp)

def Allocation (rows : X → Finset F) (a b' : X → Fin b → Finset F) : Prop :=
  ∀ x y, (∃ i, rows x ⊆ a y i) ∨ ∃ i, rows y ⊆ b' x i

theorem capacity [Nonempty X] (rows : X → Finset F) (parity : X → Bool)
    (flip : ∀ x y, x ≠ y → (rows x ∪ rows y).card ≤ p + 1 → parity x ≠ parity y)
    (a b' : X → Fin b → Finset F)
    (acap : ∀ y i, (a y i).card ≤ p + 1) (bcap : ∀ x i, (b' x i).card ≤ p + 1)
    (occurs : Allocation rows a b') : Fintype.card X ≤ 4 * b := by
  let slots : Bool × X × Fin b → Finset (X × X)
    | (false, y, i) => (sees rows (a y i)).image fun x => (x,y)
    | (true, x, i) => (sees rows (b' x i)).image fun y => (x,y)
  have bound (s) : (slots s).card ≤ 2 := by
    rcases s with ⟨_ | _, z, i⟩
    · exact card_image_le.trans (at_most_two rows parity flip _ (acap z i))
    · exact card_image_le.trans (at_most_two rows parity flip _ (bcap z i))
  have sub : (univ : Finset (X × X)) ⊆ univ.biUnion slots := by
    rintro ⟨x,y⟩ -
    rcases occurs x y with ⟨i,h⟩ | ⟨i,h⟩
    · exact mem_biUnion.mpr ⟨(false,y,i), mem_univ _,
        mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩⟩
    · exact mem_biUnion.mpr ⟨(true,x,i), mem_univ _,
        mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩⟩
  have h := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun s _ => bound s))
  simp only [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, sum_const,
    smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (Fintype.card_pos (α := X))
  exact h.trans_eq (by ring)

abbrev Pattern (k : ℕ) := Bool × Fin k × Bool

theorem patterns (k : ℕ) : Fintype.card (Pattern k) = 4 * k := by
  simp only [Pattern, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- Each of two halves is partitioned into k edges. A slot contains the
    union of the incident rows at the endpoints of one such edge. -/
def pairRows {k : ℕ} (rows : Pattern k → Finset F) (c : Bool) (i : Fin k) :=
  rows (c,i,false) ∪ rows (c,i,true)

theorem balanced {k : ℕ} (rows : Pattern k → Finset F) :
    Allocation rows (fun y => pairRows rows y.1) (fun x => pairRows rows (!x.1)) := by
  rintro ⟨c,i,f⟩ ⟨d,j,g⟩
  by_cases h : d = c
  · subst d
    left
    exact ⟨i, by cases f <;> simp [pairRows]⟩
  · have eq : d = !c := by cases c <;> cases d <;> simp_all
    subst d
    right
    exact ⟨j, by cases g <;> simp [pairRows]⟩

theorem exact_budget {k : ℕ} [NeZero k] (rows : Pattern k → Finset F) (parity : Pattern k → Bool)
    (flip : ∀ x y, x ≠ y → (rows x ∪ rows y).card ≤ p + 1 → parity x ≠ parity y)
    (pairs : ∀ c i, (pairRows rows c i).card ≤ p + 1) :
    IsLeast {n : ℕ | ∃ a b' : Pattern k → Fin n → Finset F,
      (∀ y i, (a y i).card ≤ p + 1) ∧ (∀ x i, (b' x i).card ≤ p + 1) ∧ Allocation rows a b'} k := by
  refine ⟨⟨_, _, fun y => pairs y.1, fun x => pairs (!x.1), balanced rows⟩, ?_⟩
  rintro n ⟨a,b',ha,hb,ok⟩
  have h := capacity rows parity flip a b' ha hb ok
  rw [patterns] at h
  omega

#print axioms at_most_two
#print axioms capacity
#print axioms patterns
#print axioms balanced
#print axioms exact_budget
end Audit219
