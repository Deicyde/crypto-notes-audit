import Std

/-! Positions may repeat. All statements refer to sets of positions.
Here H i y gives exactly the truth value of equation i on table y. -/

namespace Full176
variable {I Y V X : Type} {H : I → Y → Bool}

def Below (p q : I → Bool) : Prop := ∀ i, p i = true → q i = true

def Mask (H : I → Y → Bool) (y : Y) : I → Bool := fun i => H i y

def Negative (H : I → Y → Bool) (p : I → Bool) := ∃ y, Below p (Mask H y)

def Maximal (H : I → Y → Bool) (p : I → Bool) :=
  Negative H p ∧ ∀ q, Below p q → Negative H q → q = p

/-- Both right-hand sides are available for every numbered equation. -/
def Opposites (H : I → Y → Bool) := ∀ i, ∃ j, ∀ y, H j y = !(H i y)

theorem incomparable (h : Opposites H) {y z : Y}
    (le : Below (Mask H y) (Mask H z)) : Mask H y = Mask H z := by
  funext i
  obtain ⟨j,op⟩ := h i
  have first := le i
  have other := le j
  unfold Mask at *
  rw [op,op] at other
  cases a : H i y <;> cases b : H i z <;> simp_all

theorem maximal_iff (h : Opposites H) (p : I → Bool) :
    Maximal H p ↔ ∃ y, p = Mask H y := by
  constructor
  · rintro ⟨⟨y,sub⟩,big⟩
    exact ⟨y,(big _ sub ⟨y,fun _ u => u⟩).symm⟩
  · rintro ⟨y,rfl⟩
    refine ⟨⟨y,fun _ u => u⟩,?_⟩
    rintro q sub ⟨z,w⟩
    have same := incomparable h (y := y) (z := z) fun i u => w i (sub i u)
    rw [← same] at w
    funext i
    have a := sub i
    have b := w i
    cases c : q i <;> cases d : Mask H y i <;> simp_all

/-- The choice of numbered representative may depend on the whole row.
The completed column need only agree with the original on picked bits. -/
noncomputable def Row (pick : X → V → I) (x : X) (i : I) : Bool := by
  classical
  exact decide (∃ v, pick x v = i)

theorem leaf (owner : I → V) (pick : X → V → I) (post : Y → Y)
    (back : ∀ x v, owner (pick x v) = v) (violates : V → X → Y → Prop)
    (agree : ∀ x v y, H (pick x v) (post y) = H (pick x v) y)
    (detect : ∀ x v y, H (pick x v) y = false → violates v x y) :
    ∀ i, ∃ v, ∀ x y, Row pick x i = true → Mask H (post y) i = false → violates v x y := by
  classical
  intro i
  refine ⟨owner i,fun x y hx hy => ?_⟩
  obtain ⟨v,rfl⟩ := of_decide_eq_true hx
  unfold Mask at hy
  rw [back]
  exact detect x v y ((agree x v y).symm.trans hy)

#print axioms incomparable
#print axioms maximal_iff
#print axioms leaf
end Full176
