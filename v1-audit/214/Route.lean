import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open Finset

namespace ProjectedRoutes

/-- In the projection to a flat, a raise at height zero is forbidden. -/
def Avoid (x : ℤ) : List ℤ → Prop
  | [] => True
  | d :: t => d ≤ 1 ∧ (x = 0 → d ≤ 0) ∧ Avoid (x+d) t

theorem must_start_positive {x : ℤ} {t : List ℤ}
    (h : Avoid x t) (last : 0 < x + t.sum) : 0 < x := by
  induction t generalizing x with
  | nil => simpa using last
  | cons d t ih =>
    simp only [List.sum_cons, ← add_assoc] at last
    obtain ⟨hu,hz,hs⟩ := h
    have := ih hs last
    omega

variable {ι α : Type} [DecidableEq ι] [Fintype ι]

/-- For the flat omitting just i and j, r is the coordinate omitted at the start.
The unexchanged basis has r = none. -/
def height (r : Option ι) (i j : ι) : ℤ :=
  if r = some i ∨ r = some j then 1 else 0

theorem pair_lower_bound (F : Finset α) (r : α → Option ι)
    (cover : ∀ i j : ι, i ≠ j → ∃ a ∈ F, ∃ t : List ℤ,
      Avoid (height (r a) i j) t ∧ height (r a) i j + t.sum = 2) :
    Fintype.card ι - 1 ≤ #F := by
  let S := univ.filter (fun i : ι => some i ∈ F.image r)
  have small : #S ≤ #F := by
    have h : S.image some ⊆ F.image r := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    rw [← card_image_of_injective S (@Option.some.inj ι)]
    exact (card_le_card h).trans card_image_le
  have few : #(univ \ S) ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    by_contra hn
    obtain ⟨a,ha,t,ht,he⟩ := cover i j hn
    have pos := must_start_positive ht (by omega)
    have hor : r a = some i ∨ r a = some j := by
      by_contra hn'
      simp [height, hn'] at pos
    rcases hor with h|h
    · exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨a,ha,h⟩⟩)
    · exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨a,ha,h⟩⟩)
  rw [card_sdiff_of_subset (subset_univ S),card_univ] at few
  omega

theorem ordinary {d : List ℤ} (hd : ∀ z ∈ d, z ≤ 0) (k : ℕ) {x : ℤ}
    (hx : 0 < x) : Avoid x (List.replicate k 1 ++ d) := by
  induction k generalizing x with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    clear hx
    induction d generalizing x with
    | nil => trivial
    | cons z l ih =>
      have := hd z (by simp)
      exact ⟨by omega,fun _ => this,ih (fun u hu => hd u (by simp [hu]))⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ⟨le_rfl, by omega, ih (by omega)⟩

def paired (d : List ℤ) := d.flatMap (fun z => [z,1])

theorem alternating {d : List ℤ} (hd : ∀ z ∈ d, -1 ≤ z ∧ z ≤ 0)
    {x : ℤ} (hx : 2 ≤ x) : Avoid x (paired d) := by
  induction d generalizing x with
  | nil => trivial
  | cons z l ih =>
    have := hd z (by simp)
    refine ⟨by omega, by omega, le_rfl, by omega, ih ?_ (by omega)⟩
    exact fun u hu => hd u (by simp [hu])

theorem special_pair {d : List ℤ} (hd : ∀ z ∈ d, -1 ≤ z ∧ z ≤ 0) :
    Avoid 1 (paired (0 :: d)) :=
  ⟨by decide, by decide, le_rfl, by decide, alternating hd (by decide)⟩

theorem special_full (k : ℕ) : Avoid 0 (paired (List.replicate k (-1))) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ]
    exact ⟨by decide, by decide, le_rfl, by decide, ih⟩

theorem enough_starts (p : ι) : #(univ.erase p) = Fintype.card ι - 1 ∧
    ∀ i j : ι, i ≠ j → ∃ k ∈ univ.erase p, k = i ∨ k = j := by
  refine ⟨by simp, fun i j hij => ?_⟩
  by_cases h : i = p
  · subst i
    exact ⟨j, by simp [Ne.symm hij], Or.inr rfl⟩
  exact ⟨i,by simp [h],Or.inl rfl⟩

/-- A positive total over the starts supplies a safe raise-first route. -/
theorem some_positive_start (F : Finset α) (value : α → ℤ)
    (h : 0 < ∑ a ∈ F, value a) : ∃ a ∈ F, 0 < value a := by
  by_contra! bad
  exact h.not_ge (sum_nonpos bad)

/-- The singleton gates force a cover by the initial row sets. -/
theorem graph_lower (F : Finset α) (S : α → Finset ι) (t : ℕ) (ht : 0 < t)
    (count : Fintype.card ι = t * (2*t+1)) (width : ∀ a ∈ F, #(S a) ≤ 2*t)
    (cover : ∀ i, ∃ a ∈ F, ∃ d : List ℤ,
      Avoid (if i ∈ S a then 1 else 0) d ∧ (if i ∈ S a then 1 else 0) + d.sum = 2) :
    t + 1 ≤ #F := by
  have full : univ ⊆ F.biUnion S := by
    intro i _
    obtain ⟨a,ha,d,h,e⟩ := cover i
    refine mem_biUnion.mpr ⟨a,ha,?_⟩
    by_contra hn
    have := must_start_positive h (by omega)
    simp [hn] at this
  have bound : t * (2*t+1) ≤ #F * (2*t) := calc
    _ = #(univ : Finset ι) := by rw [card_univ, count]
    _ ≤ #(F.biUnion S) := card_le_card full
    _ ≤ ∑ a ∈ F, #(S a) := card_biUnion_le
    _ ≤ ∑ _a ∈ F, 2*t := sum_le_sum width
    _ = _ := by simp
  by_contra hn
  have le : #F ≤ t := by omega
  have bad := bound.trans (Nat.mul_le_mul_right (2*t) le)
  rw [Nat.mul_add, Nat.mul_one] at bad
  omega

#print axioms some_positive_start
#print axioms graph_lower
#print axioms must_start_positive
#print axioms pair_lower_bound
#print axioms ordinary
#print axioms alternating
#print axioms special_pair
#print axioms special_full
#print axioms enough_starts
end ProjectedRoutes
