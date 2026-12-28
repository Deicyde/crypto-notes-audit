import Std

/- Select just one index for each needed equation.
   Row and column assignments turn every other bit off. -/
namespace Promise176
open Classical
noncomputable section
variable {X V Y I : Type}

def onRow (pick : X → V → I) (x : X) (i : I) : Bool :=
  decide (∃ v, pick x v = i)

def onColumn (keep : I → Prop) (holds : I → Y → Prop) (y : Y) (i : I) : Bool :=
  decide (keep i ∧ holds i y)

def unsolvable (holds : I → Y → Prop) (bits : I → Bool) : Prop :=
  ¬ ∃ y, ∀ i, bits i = true → holds i y

variable (pick : X → V → I) (keep : I → Prop) (holds : I → Y → Prop)

theorem accepted (odd : ∀ x y, ¬ ∀ v, holds (pick x v) y) (x : X) :
    unsolvable holds (onRow pick x) := by
  rintro ⟨y, good⟩
  exact odd x y fun v => good _ (decide_eq_true ⟨v,rfl⟩)

theorem rejected (y : Y) : ¬unsolvable holds (onColumn keep holds y) := by
  intro bad
  exact bad ⟨y, fun _ h => (of_decide_eq_true h).2⟩

theorem leaf (owner : I → V) (back : ∀ x v, owner (pick x v) = v)
    (chosen : ∀ x v, keep (pick x v)) (violates : V → X → Y → Prop)
    (detect : ∀ x v y, ¬ holds (pick x v) y → violates v x y) :
    ∀ i, ∃ v, ∀ x y, onRow pick x i = true → onColumn keep holds y i = false → violates v x y := by
  intro i
  refine ⟨owner i, fun x y hx hy => ?_⟩
  obtain ⟨v,rfl⟩ := of_decide_eq_true hx
  rw [back]
  exact detect x v y fun h => of_decide_eq_false hy ⟨chosen x v, h⟩

theorem outside (chosen : ∀ x v, keep (pick x v)) (i : I) (notChosen : ¬keep i) (x : X) (y : Y) :
    onRow pick x i = false ∧ onColumn keep holds y i = false := by
  refine ⟨decide_eq_false ?_, decide_eq_false fun h => notChosen h.1⟩
  rintro ⟨v,rfl⟩
  exact notChosen (chosen x v)

theorem unique (owner : I → V) (back : ∀ x v, owner (pick x v) = v)
    (x : X) (v : V) (i : I) :
    (onRow pick x i = true ∧ owner i = v) ↔ i = pick x v := by
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨u,rfl⟩ := of_decide_eq_true h
    rw [back]
  · rintro rfl
    exact ⟨decide_eq_true ⟨v,rfl⟩, back x v⟩

theorem local_size (S d k w : Nat) (hs : 1 ≤ S) (hk : k < S) (hw : w ≤ d) :
    2 + 3*k + w ≤ 3*S - 1 + d ∧ 2*S ≤ 3*S - 1 + d := by omega

theorem paper_width (a b d h : Nat) (ha : 30000000 * d ≤ a * h) (hb : 100000000 * a ≤ b) :
    6000000000000000 * d ≤ (a + 2*b)*h := by
  have big := Nat.mul_le_mul_right h hb
  rw [Nat.mul_assoc] at big
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

#print axioms accepted
#print axioms rejected
#print axioms leaf
#print axioms outside
#print axioms unique
#print axioms local_size
#print axioms paper_width
end
end Promise176
