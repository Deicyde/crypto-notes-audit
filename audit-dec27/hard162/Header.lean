import Std

/- Pinned source fragments are marked by source file and line numbers.
   The universal simulator, bit reader and space formula are parameters.
   Function.update is supplied here for the memory component of a step. -/
namespace Header
local notation "ℕ" => Nat

def Function.update {α : Type} [DecidableEq α] (f : α → α) (i v j : α) : α :=
  if j = i then v else f j

-- Definitions 21
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

-- Definitions 39–78
abbrev Word (w : ℕ) : Type := BitVec w

/-- The `w` bits of a word. The first is the least significant. -/
def wordBits {w : ℕ} (u : Word w) : List Bool := (List.range w).map u.getLsbD

/-- **Definition 3.1.** A `w`-bit machine. Its state is one word, and its memory has a word at each of `2 ^ w` addresses. -/
structure Machine (w : ℕ) where
  start : Word w
  /-- The initial content of each cell. -/
  init : Word w → Word w
  /-- The address that is read in a state. -/
  raddr : Word w → Word w
  /-- The next state, given the state and the word that was read. -/
  next : Word w → Word w → Word w
  /-- The address that is written on entering a state. -/
  waddr : Word w → Word w
  /-- The word that is written there. -/
  wdata : Word w → Word w

namespace Machine

variable {w : ℕ} (M : Machine w)

/-- The state and the memory after `i` steps. -/
def run : (i : ℕ) → Word w × (Word w → Word w)
  | 0 => (M.start, M.init)
  | i + 1 =>
    let (s, mem) := run i
    let s' := M.next s (mem (M.raddr s))
    (s', Function.update mem (M.waddr s') (M.wdata s'))

def state (i : ℕ) : Word w := (M.run i).1

def memory (i : ℕ) : Word w → Word w := (M.run i).2

/-- One of the states `s₁, …, sₜ` is halting, and the first such state has the output `b`. A state is halting if its first
bit is 1, and its output is its second bit. -/
def HaltsWith (b : Bool) (t : ℕ) : Prop :=
  ∃ i < t, (M.state (i + 1)).getLsbD 0 = true ∧ (∀ j < i, (M.state (j + 1)).getLsbD 0 = false) ∧
    (M.state (i + 1)).getLsbD 1 = b


end Machine

-- Definitions 99
def query {w : ℕ} (k : Fin 6) (u v : Word w) : List Bool := unary w ++ unary k ++ wordBits u ++ wordBits v

-- Background/Strings 15–18
def leadingOnes (z : List Bool) : ℕ := (z.takeWhile id).length

/-- What follows the first zero. -/
def afterUnary (z : List Bool) : List Bool := z.drop (leadingOnes z + 1)


variable {w : Nat}

-- LowerBound 19–20
def Machine.ofAnswers (f : Fin 6 → Word w → Word w → Word w) : Machine w :=
  ⟨f 0 0 0, (f 1 · 0), (f 2 · 0), f 3, (f 4 · 0), (f 5 · 0)⟩


variable (universal : Nat → List Bool → Nat → Option (List Bool))
  (readWord : (w : Nat) → List Bool → Word w) (cubeSpace : Nat → Nat → Nat)

-- LowerBound 26–30
noncomputable def described (d w : ℕ) (x : List Bool) : Machine w :=
  .ofAnswers fun k u v => readWord w ((universal d (query k u v ++ x) x.length).getD [])

/-- The simulation of `a³` steps with words of `w` bits fits in `n` bits. -/
def Affordable (w a n : ℕ) : Prop := 0 < w ∧ 0 < a ∧ cubeSpace a w ≤ n


def diagonal (x : List Bool) : Prop :=
-- LowerBound 33–36, passing the three parameters explicitly
  let d := leadingOnes x
  let w := leadingOnes (afterUnary x)
  let a := leadingOnes (afterUnary (afterUnary x))
  Affordable cubeSpace w a x.length ∧ (described universal readWord d w x).HaltsWith false (a ^ 3)

theorem first {t u : Nat} {M : Machine w} {b c : Bool}
    (h : M.HaltsWith b t) (le : t ≤ u) : M.HaltsWith c u ↔ b = c := by
  obtain ⟨i, hi, hit, early, rfl⟩ := h
  refine ⟨fun ⟨j, _, other, prev, out⟩ => ?_, fun e => ⟨i, Nat.lt_of_lt_of_le hi le, hit, early, e⟩⟩
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · exact nomatch hit.symm.trans (prev i lt)
  · exact out
  · exact nomatch other.symm.trans (early j lt)

theorem timed {t u : Nat} {M : Machine w} {b : Bool}
    (h : M.HaltsWith b t) (le : t ≤ u) :
    (M.HaltsWith true u ↔ b = true) ∧ (M.HaltsWith false u ↔ b = false) :=
  ⟨first h le, first h le⟩

theorem no_time (M : Machine w) (b : Bool) : ¬ M.HaltsWith b 0 := by
  rintro ⟨i, h, _⟩
  omega

theorem parse (n : Nat) (z : List Bool) :
    leadingOnes (unary n ++ z) = n ∧ afterUnary (unary n ++ z) = z := by
  have h : leadingOnes (unary n ++ z) = n := by
    simp [leadingOnes, unary]
  exact ⟨h, by rw [afterUnary, h, List.drop_left' (by simp [unary] : (unary n).length = n+1)]⟩

theorem membership (d a : Nat) (x z : List Bool)
    (hx : x = unary d ++ (unary w ++ (unary a ++ z))) :
    diagonal universal readWord cubeSpace x ↔
      Affordable cubeSpace w a x.length ∧
        (described universal readWord d w x).HaltsWith false (a ^ 3) := by
  subst x
  have h₁ := parse d (unary w ++ (unary a ++ z))
  have h₂ := parse w (unary a ++ z)
  have h₃ := parse a z
  unfold diagonal
  dsimp only
  rw [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1]

-- This applies to every suffix under the same header.
theorem mismatch (d a t : Nat) (x z : List Bool) (M : Machine w) (b : Bool)
    (hx : x = unary d ++ (unary w ++ (unary a ++ z)))
    (room : Affordable cubeSpace w a x.length)
    (same : described universal readWord d w x = M)
    (le : t ≤ a ^ 3) (halt : M.HaltsWith b t) :
    diagonal universal readWord cubeSpace x ↔ b = false := by
  rw [membership universal readWord cubeSpace d a x z hx, same, and_iff_right room, first halt le]

def invert (label : Bool) : Word 2 := if label then 1 else 3

theorem one_step (label : Bool) :
    (Machine.ofAnswers (w := 2) (fun _ _ _ => invert label)).HaltsWith false (1 ^ 3) ↔
      label = true := by
  have h : (Machine.ofAnswers (w := 2) (fun _ _ _ => invert label)).HaltsWith (!label) (1 ^ 3) := by
    exact ⟨0, by decide, by cases label <;> decide, fun j hj => by omega, by cases label <;> decide⟩
  rw [first h (Nat.le_refl _)]
  cases label <;> decide

theorem embed (d : Nat) (x z : List Bool) (label : Bool)
    (hx : x = unary d ++ (unary 2 ++ (unary 1 ++ z)))
    (space : cubeSpace 1 2 ≤ x.length)
    (decode : ∀ v : Word 2, readWord 2 (wordBits v) = v)
    (out : ∀ (k : Fin 6) (u v : Word 2),
      universal d (query k u v ++ x) x.length = some (wordBits (invert label))) :
    diagonal universal readWord cubeSpace x ↔ label = true := by
  have room : Affordable cubeSpace 2 1 x.length := ⟨by decide, by decide, space⟩
  rw [membership universal readWord cubeSpace d 1 x z hx, and_iff_right room]
  simp only [described, out, Option.getD_some, decode]
  exact one_step label

#print axioms first
#print axioms timed
#print axioms no_time
#print axioms parse
#print axioms membership
#print axioms mismatch
#print axioms one_step
#print axioms embed


theorem open_field (x : List Bool) (h : 0 < leadingOnes (afterUnary x)) :
    ∃ d y, x = unary d ++ (true :: y) := by
  induction x with
  | nil => simp [afterUnary, leadingOnes] at h
  | cons b xs ih =>
    cases b with
    | false =>
      have pos : 0 < leadingOnes xs := by simpa [afterUnary, leadingOnes] using h
      cases xs with
      | nil => simp [leadingOnes] at pos
      | cons c t =>
        cases c
        · simp [leadingOnes] at pos
        · exact ⟨0, t, rfl⟩
    | true =>
      have e : afterUnary (true :: xs) = afterUnary xs := by simp [afterUnary, leadingOnes]
      rw [e] at h
      obtain ⟨d, y, hy⟩ := ih h
      exact ⟨d+1, y, by simp [unary, List.replicate_succ, hy]⟩

theorem two_marks (x : List Bool) (h : diagonal universal readWord cubeSpace x) :
    ∃ d v z, x = unary d ++ (true :: (unary v ++ (true :: z))) := by
  have ha : 0 < leadingOnes (afterUnary (afterUnary x)) := h.1.2.1
  obtain ⟨d, y, rfl⟩ := open_field x h.1.1
  rw [(parse d _).2] at ha
  have e : afterUnary (true :: y) = afterUnary y := by simp [afterUnary, leadingOnes]
  rw [e] at ha
  obtain ⟨v, z, rfl⟩ := open_field y ha
  exact ⟨d, v, z, rfl⟩

def restore (y : List Bool) : List Bool :=
  unary (leadingOnes y) ++
    (true :: (unary (leadingOnes (afterUnary y)) ++ (true :: afterUnary (afterUnary y))))

-- A single map from strings two bits shorter covers every member,
-- including the case when the last field runs off the end.
theorem quarter (x : List Bool) (h : diagonal universal readWord cubeSpace x) :
    ∃ y, y.length + 2 = x.length ∧ restore y = x := by
  obtain ⟨d, v, z, rfl⟩ := two_marks universal readWord cubeSpace x h
  refine ⟨unary d ++ (unary v ++ z), by simp; omega, ?_⟩
  unfold restore
  rw [(parse d _).1, (parse d _).2, (parse v _).1, (parse v _).2]

#print axioms open_field
#print axioms two_marks
#print axioms quarter

end Header
