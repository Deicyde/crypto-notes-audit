import Std

/- Finite chains in a finite involution-invariant subcomplex. An index
   chooses one orbit, and a bit distinguishes its two simplices. -/
namespace Discs189

abbrev Chain (A : Type) := A → Bool → Bool

variable {A B C : Type}

def zero (A : Type) : Chain A := fun _ _ => false
def add (x y : Chain A) : Chain A := fun i b => xor (x i b) (y i b)
def deck (x : Chain A) : Chain A := fun i b => x i (!b)
def transfer (x : Chain A) : Chain A := add x (deck x)
def half (x : Chain A) : Chain A := fun i b => if b then x i b else false

theorem transfer_half {x : Chain A} (h : transfer x = zero A) :
    transfer (half x) = x := by
  funext i b
  have pair := congrFun (congrFun h i) false
  simp only [transfer, deck, add, zero, Bool.not_false] at pair
  cases b <;> simp [transfer, add, deck, half] <;>
    cases hx : x i true <;> cases hy : x i false <;> simp_all

theorem transfer_diff {x y : Chain A} (h : transfer x = transfer y) :
    ∃ e, transfer e = add x y := by
  apply Exists.intro (half (add x y))
  apply transfer_half
  funext i b
  have pair := congrFun (congrFun h i) b
  simp only [transfer, deck, add, zero] at pair ⊢
  revert pair
  generalize x i b = a
  generalize x i (!b) = c
  generalize y i b = d
  generalize y i (!b) = e
  cases a <;> cases c <;> cases d <;> cases e <;> decide

/-- If a chain map is additive and commutes with the free involution,
it commutes with transfer. -/
structure Compatible (f : Chain A → Chain B) : Prop where
  sum : ∀ x y, f (add x y) = add (f x) (f y)
  equiv : ∀ x, f (deck x) = deck (f x)

theorem Compatible.tr {f : Chain A → Chain B} (laws : Compatible f) (x : Chain A) :
    f (transfer x) = transfer (f x) := by
  rw [transfer, laws.sum, laws.equiv]
  rfl

/-- Double any filling of the path followed by its deck translate.
Its lifted mod-two chain is a nonzero cycle. -/
theorem detection (d₂ : Chain A → Chain B) (d₁ : Chain B → Chain C)
    (aug : Chain C → Bool) (f : Compatible d₂) (g : Compatible d₁)
    (dSquare : ∀ c, d₁ (d₂ c) = zero C) (dAug : ∀ e, aug (d₁ e) = false)
    (addAug : ∀ x y, aug (add x y) = xor (aug x) (aug y))
    (deckAug : ∀ x, aug (deck x) = aug x)
    (c : Chain A) (path : Chain B) (v : Chain C)
    (boundary : d₂ c = transfer path) (ends : d₁ path = transfer v) (one : aug v = true) :
    d₂ (transfer c) = zero B ∧ transfer c ≠ zero A := by
  constructor
  · rw [f.tr, boundary]
    funext i b
    simp only [transfer, add, deck, zero, Bool.not_not]
    generalize path i b = x
    generalize path i (!b) = y
    cases x <;> cases y <;> decide
  · intro vanishes
    have hc := transfer_half vanishes
    have h : transfer (d₂ (half c)) = transfer path := by rw [← f.tr, hc, boundary]
    obtain ⟨e, he⟩ := transfer_diff h
    have h' : transfer (d₁ e) = transfer v := by
      rw [← g.tr, he, g.sum, dSquare, ends]
      funext i b
      simp [zero, add]
    obtain ⟨z, hz⟩ := transfer_diff h'
    have h0 : aug (transfer z) = false := by rw [transfer, addAug, deckAug]; simp
    rw [hz, addAug, dAug, one] at h0
    contradiction

#print axioms transfer_half
#print axioms transfer_diff
#print axioms Compatible.tr
#print axioms detection

end Discs189
