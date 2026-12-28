import Std

namespace Critical169

/-- A chain of implications, with an explicit closing edge at the end. -/
def chain (first : Prop) : Prop → List Prop → Prop
  | u, [] => (u → first)
  | u, v :: vs => (u → v) ∧ chain first v vs

theorem forward {p q : Prop} {xs : List Prop} (h : chain p q xs) :
    (q → p) ∧ (q → ∀ x ∈ xs, x) ∧ (∀ x ∈ xs, x → p) := by
  induction xs generalizing q with
  | nil => exact ⟨h,by simp,by simp⟩
  | cons u us ih =>
    obtain ⟨toP,fromU,rest⟩ := ih h.2
    refine ⟨fun y => toP (h.1 y),?_,?_⟩
    · intro y x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h.1 y
      · exact fromU (h.1 y) x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact toP
      · exact rest x hx

theorem agree (p : Prop) (xs : List Prop) (h : chain p p xs) :
    ∀ x ∈ xs, x ↔ p :=
  fun x hx => ⟨(forward h).2.2 x hx,fun hp => (forward h).2.1 hp x hx⟩

def expand (a b c d q : Prop) := (a ∨ b ∨ q) ∧ (¬q ∨ c ∨ d)
def pad (a b w : Prop) := (a ∨ b ∨ w) ∧ (a ∨ b ∨ ¬w)

theorem expand_iff (a b c d : Prop) : (∃ q, expand a b c d q) ↔ a ∨ b ∨ c ∨ d := by
  constructor
  · rintro ⟨q,h,g⟩
    grind
  · intro h
    exact ⟨c ∨ d, h, Classical.em _ |>.symm⟩

theorem pad_iff (a b w : Prop) : pad a b w ↔ a ∨ b := by unfold pad; grind

/-- A choice of selector which depends only on the third literal
when the fourth literal is known false under substitution. -/
theorem honest (a b c : Prop) : expand a b c False c ↔ a ∨ b ∨ c := by
  unfold expand
  grind

/-- Both choices of which output to falsify, when all inputs are false. -/
theorem split_delete (first : Prop) :
    ∃ q : Prop, ((False ∨ False ∨ q) ↔ ¬first) ∧ ((¬q ∨ False ∨ False) ↔ first) := by
  exact ⟨¬first,by simp,by simp⟩

theorem pad_delete (first : Prop) :
    ∃ w : Prop, ((False ∨ False ∨ w) ↔ ¬first) ∧ ((False ∨ False ∨ ¬w) ↔ first) := by
  exact ⟨¬first,by simp,by simp⟩

/-- The variables a,b,c count the rows of each width after copying.
The original cleaned list has length h. -/
theorem total (a b c h : Nat) (used : 2 ≤ a + b + c) (size : a + b + c ≤ 4 * h)
    (ternary : c ≤ h) :
    let m := a + b + c
    let L := 2*m+c
    let rows := (4*L-2) + 3*m + 3*a + 5*b + 10*c
    rows = 14*a + 16*b + 25*c - 2 ∧ rows ≤ 73*h - 2 := by
  dsimp
  omega

/-- In addition to the parent links, a node contributes its own
positive skip occurrences and negative selection occurrences. -/
theorem node_limits (width : Nat) (cap : width ≤ 3) (byRoot : Bool)
    (internal : byRoot = true → width = 0) :
    let skipOwn := if width = 0 then 3 else if width = 1 then 3 else 1 + width
    let selectOwn := if width = 0 then 1 else width
    let skipParent := if byRoot then 2 else 1
    let selectPos := 2
    let selectNeg := if byRoot then 2 else 1
    skipOwn + skipParent ≤ 5 ∧ skipOwn ≤ 4 ∧ skipParent ≤ 2 ∧
    selectOwn + selectPos + selectNeg ≤ 6 ∧ selectOwn + selectNeg ≤ 4 := by
  cases byRoot <;> simp <;> grind

#print axioms forward
#print axioms agree
#print axioms expand_iff
#print axioms pad_iff
#print axioms honest
#print axioms split_delete
#print axioms pad_delete
#print axioms total
#print axioms node_limits
end Critical169
