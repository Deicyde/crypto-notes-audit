import Std

namespace Audit166.Machine

local notation "ℕ" => Nat
abbrev Set (α : Type) := α → Prop
instance {α : Type} : Membership α (Set α) := ⟨fun s a => s a⟩
variable {α K : Type}

-- Begin CC0 excerpt, anthropics/crypto-notes, Definitions.lean 19–58.
/-- What a cell of the tape holds: `⊢`, a letter, or `⊣`. -/
inductive TapeSymbol (α : Type)
  | leftEnd
  | letter (a : α)
  | rightEnd

/-- The cells `0, …, n + 1` hold `⊢ w₁ ⋯ wₙ ⊣`. The head never reaches any other cell. -/
def tape (w : List α) : ℕ → TapeSymbol α
  | 0 => .leftEnd
  | i + 1 => if _ : i < w.length then .letter w[i] else .rightEnd

/-- A movement of the head. -/
inductive Move
  | left
  | stay
  | right

/-- The cell that a movement leads to. -/
def Move.apply : Move → ℕ → ℕ
  | left, i => i - 1
  | stay, i => i
  | right, i => i + 1

/-- One step of a two-way automaton: it enters the state `r` and moves its head, or it halts. -/
inductive Transition (K : Type)
  | go (r : K) (d : Move)
  | accept
  | reject

/-- A two-way deterministic automaton. The only restriction is that the head does not pass the end markers. -/
structure TwoDFA (α K : Type) where
  start : K
  δ : K → TapeSymbol α → Transition K
  not_left : ∀ p r, δ p .leftEnd ≠ .go r .left
  not_right : ∀ p r, δ p .rightEnd ≠ .go r .right

/-- On input `w`, started in the state `p` on the cell `i`, the automaton accepts after finitely many steps. -/
inductive TwoDFA.AcceptsFrom (M : TwoDFA α K) (w : List α) : K → ℕ → Prop
  | accept {p i} : M.δ p (tape w i) = .accept → AcceptsFrom M w p i
  | go {p i r d} : M.δ p (tape w i) = .go r d → AcceptsFrom M w r (d.apply i) → AcceptsFrom M w p i
-- End excerpt.
-- Begin CC0 excerpt, anthropics/crypto-notes, Definitions.lean 63–73.
/-- A two-way nondeterministic automaton has a set of possible transitions in place of a single one. -/
structure TwoNFA (α K : Type) where
  start : K
  δ : K → TapeSymbol α → Set (Transition K)
  not_left : ∀ p r, .go r .left ∉ δ p .leftEnd
  not_right : ∀ p r, .go r .right ∉ δ p .rightEnd

/-- On input `w`, some computation from the state `p` on the cell `i` accepts. -/
inductive TwoNFA.AcceptsFrom (N : TwoNFA α K) (w : List α) : K → ℕ → Prop
  | accept {p i} : .accept ∈ N.δ p (tape w i) → AcceptsFrom N w p i
  | go {p i r d} : .go r d ∈ N.δ p (tape w i) → AcceptsFrom N w r (d.apply i) → AcceptsFrom N w p i
-- End excerpt.

def spin : TwoDFA Bool Unit where
  start := ()
  δ := fun _ _ => .go () .stay
  not_left := by intro _ _ h; cases h
  not_right := by intro _ _ h; cases h

def swap : Transition K → Transition K
  | .accept => .reject
  | .reject => .accept
  | .go p d => .go p d

theorem spin_same (p : Unit) (a : TapeSymbol Bool) :
    swap (spin.δ p a) = spin.δ p a := rfl

theorem spin_no (w : List Bool) (q : Unit) (i : Nat) : ¬spin.AcceptsFrom w q i := by
  intro h
  induction h with
  | accept e => cases e
  | go _ _ ih => exact ih

/-- Start has an immediate accepting branch. The other branch never accepts. -/
def branch : TwoNFA Bool Bool where
  start := false
  δ := fun p _ t => (p = false ∧ t = .accept) ∨ t = .go true .stay
  not_left := by rintro _ _ (⟨_,h⟩|h) <;> cases h
  not_right := by rintro _ _ (⟨_,h⟩|h) <;> cases h

theorem branch_iff (w : List Bool) (p : Bool) (i : Nat) :
    branch.AcceptsFrom w p i ↔ p = false := by
  constructor
  · intro h
    induction h with
    | accept m =>
      rcases m with h|h
      · exact h.1
      · cases h
    | go m _ ih =>
      rcases m with ⟨_,h⟩|h
      · cases h
      · cases h; contradiction
  · intro h
    exact .accept (Or.inl ⟨h,rfl⟩)

/-- At an unreachable letter 0, state true both accepts and loops. -/
def next : Bool → TapeSymbol Bool → Transition Bool → Prop
  | false, .leftEnd, t => t = .go false .right
  | false, .letter true, t => t = .go true .stay
  | false, _, t => t = .reject
  | true, .letter false, t => t = .accept ∨ t = .go true .stay
  | true, _, t => t = .accept

def hidden : TwoNFA Bool Bool where
  start := false
  δ := next
  not_left := by intro p q; cases p <;> intro h <;> cases h
  not_right := by intro p q; cases p <;> intro h <;> cases h

theorem one_yes : hidden.AcceptsFrom [true] hidden.start 0 :=
  .go (r := false) (d := .right) (by exact Eq.refl _) <|
    .go (r := true) (d := .stay) (by exact Eq.refl _) <| .accept (by exact Eq.refl _)

theorem zero_no : ¬hidden.AcceptsFrom [false] hidden.start 0 := by
  intro h
  cases h with
  | accept m => cases m
  | go m r =>
    cases m
    cases r with
    | accept m => cases m
    | go m _ => cases m

theorem hidden_loop :
    Transition.accept ∈ hidden.δ true (tape [false] 1) ∧
    Transition.go true .stay ∈ hidden.δ true (tape [false] 1) :=
  ⟨Or.inl rfl,Or.inr rfl⟩

/-- In characteristic two, the equations at the left marker of branch allow
    zero start count. The hidden state at letter zero has no solution. -/
theorem count_check :
    (∃ s q : Bool, s = false ∧ s = !q ∧ q = q) ∧
    (¬∃ q : Bool, q = !q) := by decide

#print axioms spin_same
#print axioms spin_no
#print axioms branch_iff
#print axioms one_yes
#print axioms zero_no
#print axioms hidden_loop
#print axioms count_check

end Audit166.Machine
