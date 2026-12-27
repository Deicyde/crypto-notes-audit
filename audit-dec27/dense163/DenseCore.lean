import Std

/-! Independent semantic check of the replacement for the repeated
19-clause blocks in Note 163. Each original clause has three positions.
The index types for clauses and variables need not be the same. -/

namespace Dense163

abbrev Pos := Fin 3
abbrev Formula (I V : Type) := I → Pos → V × Bool
abbrev Copies (V : Type) := V → Bool → Pos → Bool

def Sat {I V : Type} (F : Formula I V) : Prop :=
  ∃ v : V → Bool, ∀ i, ∃ p, v (F i p).1 = (F i p).2

/-- Neither value of h can allow both copies to be true. -/
def guard (a b h : Bool) : Prop :=
  (a = false ∨ b = false ∨ h = true) ∧ (a = false ∨ b = false ∨ h = false)

def clause (a b c z h : Bool) : Prop :=
  (a = true ∨ b = true ∨ z = true) ∧
  (z = false ∨ c = true ∨ h = true) ∧ (z = false ∨ c = true ∨ h = false)

theorem guard_iff (a b h : Bool) : guard a b h ↔ ¬(a = true ∧ b = true) := by
  unfold guard; cases a <;> cases b <;> cases h <;> decide

theorem choose_last (a b c h : Bool) :
    clause a b c c h ↔ a = true ∨ b = true ∨ c = true := by
  unfold clause; cases a <;> cases b <;> cases c <;> cases h <;> decide

theorem read_clause (a b c z h : Bool) :
    clause a b c z h → a = true ∨ b = true ∨ c = true := by
  unfold clause; cases a <;> cases b <;> cases c <;> cases z <;> cases h <;> decide

variable {I V : Type}

def atCopy (F : Formula I V) (w : Copies V) (i : I) (p : Pos) : Bool :=
  w (F i p).1 (F i p).2 p

def Core (F : Formula I V) (h : Bool) : Prop :=
  ∃ (w : Copies V) (z : I → Bool),
    (∀ j p q, guard (w j false p) (w j true q) h) ∧
    (∀ i, clause (atCopy F w i 0) (atCopy F w i 1) (atCopy F w i 2) (z i) h)

/-- Copy the value of each literal into all three positions. -/
theorem encode {F : Formula I V} (sat : Sat F) (h : Bool) : Core F h := by
  obtain ⟨v, hv⟩ := sat
  let w : Copies V := fun j b _ => v j == b
  refine ⟨w, fun i => atCopy F w i 2, ?_, ?_⟩
  · intro j p q
    rw [guard_iff]
    cases e : v j <;> simp [w,e]
  · intro i
    rw [choose_last]
    obtain ⟨p, hp⟩ := hv i
    have ok : atCopy F w i p = true := by simp [atCopy, w, hp]
    have places : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
    rcases places p with rfl | rfl | rfl
    · exact .inl ok
    · exact .inr (.inl ok)
    · exact .inr (.inr ok)

/-- Pick true for a variable exactly when at least one positive
copy is true. All copies can be false for an unused variable. -/
theorem decode {F : Formula I V} {h : Bool} (solved : Core F h) : Sat F := by
  classical
  obtain ⟨w,z,agree,ok⟩ := solved
  let v (j : V) : Bool := if ∃ p, w j true p = true then true else false
  have sound (j : V) (b : Bool) (p : Pos) (t : w j b p = true) : v j = b := by
    cases b with
    | true => exact ite_eq_left ⟨p,t⟩
    | false =>
      apply ite_eq_right
      rintro ⟨q,u⟩
      exact (guard_iff ..).mp (agree j p q) ⟨t,u⟩
  refine ⟨v, fun i => ?_⟩
  have sat : ∃ p, atCopy F w i p = true := by
    rcases read_clause _ _ _ _ _ (ok i) with a | b | c
    · exact ⟨0,a⟩
    · exact ⟨1,b⟩
    · exact ⟨2,c⟩
  obtain ⟨p,t⟩ := sat
  exact ⟨p, sound _ _ p t⟩

theorem exact_core (F : Formula I V) (h : Bool) : Core F h ↔ Sat F :=
  ⟨decode, fun sat => encode sat h⟩

/-- Closed counts, including the final wraparound cycle. The high
names occupy one digit width in any base at least two. -/
theorem counts (m N : Nat) (positive : 0 < m) (room : 56*m+4 ≤ N) :
    let g := 14*m-1
    let R := N-4*g
    8 ≤ R ∧ 4*g+R = N ∧ 21*m + 3*g + R = N+7*m+1 ∧
    N+7*m+1 < 2*(N+1) := by
  dsimp
  omega

/-- Constant bytes per high block when each printed variable
number has w decimal digits. Sign characters are counted separately. -/
theorem byte_count (w : Nat) :
    let line := 3*w+5
    line + (line+1) + (line+2) + 9*((line+2)+(line+3)) = 63*w+153 := by
  dsimp
  omega

/-- Selection of one true literal per clause on distinct variables
is enough for satisfiability. The matching itself uses Hall's theorem. -/
theorem matching_suffices (F : Formula I V) (p : I → Pos)
    (inj : ∀ i j, (F i (p i)).1 = (F j (p j)).1 → i = j) : Sat F := by
  classical
  let v (j : V) := if a : ∃ i, (F i (p i)).1 = j then
      (F (Classical.choose a) (p (Classical.choose a))).2 else false
  refine ⟨v, fun i => ⟨p i, ?_⟩⟩
  have hi : ∃ l, (F l (p l)).1 = (F i (p i)).1 := ⟨i,rfl⟩
  dsimp only [v]
  rw [dite_eq_left hi, inj _ _ (Classical.choose_spec hi)]

#print axioms guard_iff
#print axioms choose_last
#print axioms read_clause
#print axioms encode
#print axioms decode
#print axioms exact_core
#print axioms counts
#print axioms byte_count
#print axioms matching_suffices
end Dense163
