
namespace Model155
open Nechiporuk Finset

variable {b : ℕ}
abbrev Index (b : ℕ) := Fin (2 ^ b)
abbrev Rest (j : Index b) := {i // i ≠ j}

/-- Fix all but one word. A duplicate is either already present outside, or a
membership hit for the trial word. -/
theorem duplicate_iff (x : Index b × Fin (2 * b) → Bool) (j : Index b) :
    twoEqualWords b x ↔
      (∃ u v : Rest j, u ≠ v ∧ ∀ i, x (u.val,i) = x (v.val,i)) ∨
      ∃ u : Rest j, ∀ i, x (j,i) = x (u.val,i) := by
  constructor
  · rintro ⟨u,v,ne,h⟩
    by_cases uj : u = j
    · subst u
      exact .inr ⟨⟨v, ne.symm⟩,h⟩
    by_cases vj : v = j
    · subst v
      exact .inr ⟨⟨u,uj⟩,fun i => (h i).symm⟩
    exact .inl ⟨⟨u,uj⟩,⟨v,vj⟩,fun eq => ne (congrArg Subtype.val eq),h⟩
  · rintro (⟨u,v,ne,h⟩ | ⟨u,h⟩)
    · exact ⟨_,_,fun eq => ne (Subtype.ext eq),h⟩
    · exact ⟨_,_,u.property.symm,h⟩

variable {j : Index b} (tag : Rest j ↪ Word b) (pair : Word b × Word b ↪ Word (2 * b))

def assign (f : Rest j → Word b) (y : Word (2 * b)) (z : Index b × Fin (2 * b)) : Bool :=
  if h : z.1 = j then y z.2 else pair (tag ⟨z.1,h⟩, f ⟨z.1,h⟩) z.2

theorem identifies (f g : Rest j → Word b) (u : Rest j) :
    twoEqualWords b (assign tag pair f (pair (tag u,g u))) ↔ g u = f u := by
  rw [duplicate_iff _ j]
  have atRest (v : Rest j) (i) :
      assign tag pair f (pair (tag u,g u)) (v.val,i) = pair (tag v,f v) i := by
    simp [assign, v.property]
  have atJ (i) : assign tag pair f (pair (tag u,g u)) (j,i) = pair (tag u,g u) i := by
    simp [assign]
  simp only [atRest, atJ, ← funext_iff, pair.injective.eq_iff, Prod.mk.injEq, tag.injective.eq_iff]
  constructor
  · rintro (⟨v,w,ne,eq,_⟩ | ⟨v,eq,h⟩)
    · exact False.elim (ne eq)
    · rwa [← eq] at h
  · exact fun h => .inr ⟨u,rfl,h⟩

theorem identifies_all (f g : Rest j → Word b) :
    (∀ u, twoEqualWords b (assign tag pair f (pair (tag u,g u)))) ↔ g = f := by
  simp only [identifies, funext_iff]

theorem rest_card (j : Index b) : Fintype.card (Rest j) = 2^b - 1 := by
  simp [Rest,Index]

theorem encodings (j : Index b) :
    Nonempty (Rest j ↪ Word b) ∧ Nonempty (Word b × Word b ↪ Word (2*b)) := by
  constructor <;> apply Function.Embedding.nonempty_of_card_le
  · simp [Word]
  · simp [Word, two_mul, pow_add]

/-- A common ordering on costly edges recurs on an exponentially large
family of outside assignments. Count all rank maps, even nonpermutations. -/
theorem large_class (j : Index b) {h : ℕ} (hs : h ≤ 2^b - 1)
    (order : (Rest j → Word b) → (Fin h → Fin h)) :
    ∃ code, 2^(b*(2^b - 1 - h)) ≤ #{f | order f = code} := by
  have : Nonempty (Fin h → Fin h) := ⟨id⟩
  apply Fintype.exists_le_card_fiber_of_mul_le_card order
  rw [Fintype.card_fun, Fintype.card_fun, rest_card]
  simp only [Fintype.card_fin, Word, Fintype.card_fun, Fintype.card_bool]
  rw [pow_mul]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hs.trans (Nat.sub_le _ _)) h)) ?_
  rw [← pow_add, Nat.add_sub_of_le hs]

/-- Any Boolean gap table determining acceptance on the tagged probes must fit
all the outside functions. The graph-to-table argument is in the report. -/
theorem gap_bits {h : ℕ} (code : (Rest j → Word b) → Fin (h+1) × Fin (h+1) → Bool)
    (transfer : ∀ f g, code f = code g → ∀ u,
      twoEqualWords b (assign tag pair f (pair (tag u,f u))) →
      twoEqualWords b (assign tag pair g (pair (tag u,f u)))) :
    b * (2^b - 1) ≤ (h+1)^2 := by
  have inj : Function.Injective code := by
    intro f g eq
    exact (identifies_all tag pair g f).mp fun i =>
      transfer f g eq i ((identifies_all tag pair f f).mpr rfl i)
  have cnt := Fintype.card_le_of_injective code inj
  rw [Fintype.card_fun, rest_card] at cnt
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at cnt
  rw [← pow_mul, ← sq] at cnt
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cnt

#print axioms duplicate_iff
#print axioms identifies
#print axioms identifies_all
#print axioms rest_card
#print axioms encodings
#print axioms large_class
#print axioms gap_bits
end Model155
