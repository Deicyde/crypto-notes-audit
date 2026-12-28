import Pinned
open FiveNGates

namespace Bias143
variable {n : Nat} {x y z : BitString n}

def keep (s : Fin n → Bool) (x : BitString n) : BitString n :=
  fun i => if s i then x i else false

theorem keep_cross (s : Fin n → Bool) (h : keep s y = keep s x) (z : BitString n) :
    keep s (x+y+z) = keep s z := by
  funext i
  have e := congrFun h i
  change (if s i then ((x i ^^ y i) ^^ z i) else false) = _
  cases a : s i <;> simp [keep,a] at e ⊢
  simp [e]

theorem cross_left (x z : BitString n) : x+x+z = z := by
  funext i
  change ((x i ^^ x i) ^^ z i) = z i
  simp

theorem cross_right (x y : BitString n) : x+y+x = y := by
  funext i
  change ((x i ^^ y i) ^^ x i) = y i
  cases x i <;> cases y i <;> rfl

/-- The header fixes a prefix and a selector. A selected header names
    the side pinned to a singleton. Unselected headers have no such side. -/
structure Partition (n : Nat) where
  header : Fin n → Bool
  color : Fin n → Bool
  mode : BitString n → Option Bool
  g : BitString n → Bool

namespace Partition
variable (P : Partition n)

def key := keep P.header

def answer (x : BitString n) : Bool :=
  if P.mode (P.key x) = none then false else P.g x

def other (b : Bool) := keep fun i => P.color i != b

def view (b : Bool) (x : BitString n) :=
  (P.key x, P.answer x, if P.mode (P.key x) = some b then x else P.other b x)

theorem reveal {b : Bool} (same : P.view b y = P.view b x) : P.answer y = P.answer x :=
  (Prod.mk.inj (Prod.mk.inj same).2).1

theorem header_eq {b : Bool} (same : P.view b y = P.view b x) : P.key y = P.key x :=
  (Prod.mk.inj same).1

theorem singleton {b : Bool} (pin : P.mode (P.key x) = some b) :
    P.view b y = P.view b x ↔ y = x := by
  refine ⟨fun h => ?_,fun h => congrArg _ h⟩
  have e := (Prod.mk.inj (Prod.mk.inj h).2).2
  simpa [P.header_eq h,pin] using e

theorem loose {b : Bool} (pin : P.mode (P.key x) ≠ some b) :
    P.view b y = P.view b x ↔
      P.key y = P.key x ∧ P.answer y = P.answer x ∧ P.other b y = P.other b x := by
  constructor
  · intro h
    exact ⟨P.header_eq h,P.reveal h,by
      simpa [P.header_eq h,pin] using (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  · rintro ⟨k,a,e⟩
    simp [view,k,a,e,pin]

theorem fixes_other {b : Bool} (same : P.view b y = P.view b x)
    (i : Fin n) (hi : P.color i ≠ b) : y i = x i := by
  by_cases e : P.mode (P.key x) = some b
  · exact congrFun ((P.singleton e).mp same) i
  have h := congrFun ((P.loose e).mp same).2.2 i
  simpa [other,keep,hi] using h

theorem combine : Combinable P.view := by
  intro b x y z hy hz
  by_cases a : P.mode (P.key x) = some b
  · rw [(P.singleton a).mp hy,cross_left]
  by_cases c : P.mode (P.key x) = some (!b)
  · rw [(P.singleton c).mp hz,cross_right]
    exact hy
  have m : P.mode (P.key x) = none := by
    cases e : P.mode (P.key x) with
    | none => rfl
    | some u => cases b <;> cases u <;> simp_all
  have k : P.key (x+y+z) = P.key z := keep_cross P.header (P.header_eq hy) z
  have q : P.mode (P.key z) = none := by rw [P.header_eq hz,m]
  refine (P.loose (x := z) (b := b) (by simp [q])).mpr ⟨k,?_,?_⟩
  · simp [answer,k,q]
  · exact keep_cross _ ((P.loose a).mp hy).2.2 z

end Partition

#print axioms keep_cross
#print axioms cross_left
#print axioms cross_right
#print axioms Partition.reveal
#print axioms Partition.header_eq
#print axioms Partition.singleton
#print axioms Partition.loose
#print axioms Partition.fixes_other
#print axioms Partition.combine
end Bias143
