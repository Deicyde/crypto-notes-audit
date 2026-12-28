import Std

namespace Surface180

/-- Here n counts vertices prior to filling. -/
theorem sizes (s g n : Nat) (pos : 0 < s) (vertices : 0 < n)
    (euler : s + 12 = 6 * (2 * g + n)) :
    6 ∣ s ∧ 6 ≤ s ∧ 2 < 2 * g + n ∧
    (2 + s / 6 - n) / 2 = g ∧
    (s = 6 ↔ (g = 0 ∧ n = 3) ∨ (g = 1 ∧ n = 1)) ∧
    (n = 1 → 2 ≤ g → s = 12 * g - 6 ∧ 18 ≤ s) := by
  omega

/-- In the opposite direction, every permitted signature gives a positive size. -/
theorem signatures (g n : Nat) (negative : 2 < 2 * g + n) :
    ∃ s : Nat, 0 < s ∧ s + 12 = 6 * (2 * g + n) := by
  exact ⟨6 * (2 * g + n) - 12, by omega, by omega⟩

abbrev Dart := Fin 6
abbrev Row := List Dart

/-- Rows of the edge reversal after fixing both oriented faces. -/
def rows : List Row :=
  [[1, 0, 3, 2, 5, 4], [1, 0, 4, 5, 2, 3], [1, 0, 5, 4, 3, 2],
   [2, 3, 0, 1, 5, 4], [2, 4, 0, 5, 1, 3], [2, 5, 0, 4, 3, 1],
   [3, 2, 1, 0, 5, 4], [3, 4, 5, 0, 1, 2], [3, 5, 4, 0, 2, 1],
   [4, 2, 1, 5, 0, 3], [4, 3, 5, 1, 0, 2], [4, 5, 3, 2, 0, 1],
   [5, 2, 1, 4, 3, 0], [5, 3, 4, 1, 2, 0], [5, 4, 3, 2, 1, 0]]

/-- Prefix tests for an involution, split to keep the finite checks small. -/
def local3 (a b c d : Dart) : Prop := d ≠ 3 ∧ (d = 0 ↔ a = 3) ∧ (d = 1 ↔ b = 3) ∧ (d = 2 ↔ c = 3)
instance (a b c d : Dart) : Decidable (local3 a b c d) := by unfold local3; infer_instance

def local4 (a b c d e : Dart) : Prop := e ≠ 4 ∧ (e = 0 ↔ a = 4) ∧ (e = 1 ↔ b = 4) ∧ (e = 2 ↔ c = 4) ∧ (e = 3 ↔ d = 4)
instance (a b c d e : Dart) : Decidable (local4 a b c d e) := by unfold local4; infer_instance

def local5 (a b c d e f : Dart) : Prop := f ≠ 5 ∧ (f = 0 ↔ a = 5) ∧ (f = 1 ↔ b = 5) ∧ (f = 2 ↔ c = 5) ∧ (f = 3 ↔ d = 5) ∧ (f = 4 ↔ e = 5)
instance (a b c d e f : Dart) : Decidable (local5 a b c d e f) := by unfold local5; infer_instance

def rest (a b c : Dart) : Prop :=
      ∀ d : Dart, (local3 a b c d) →
      ∀ e : Dart, (local4 a b c d e) →
      ∀ f : Dart, (local5 a b c d e f) →
      [a, b, c, d, e, f] ∈ rows
instance (a b c : Dart) : Decidable (rest a b c) := by unfold rest; infer_instance

/-- Every fixed-point-free involution on the six darts occurs in the table. -/
theorem complete (r : Dart → Dart) (noFixed : ∀ i, r i ≠ i) (undo : ∀ i, r (r i) = i) :
    [r 0, r 1, r 2, r 3, r 4, r 5] ∈ rows := by
  have paired (i j : Dart) : r i = j ↔ r j = i :=
    ⟨fun h => h ▸ undo i, fun h => h ▸ undo j⟩
  have check :
      ∀ a : Dart, (a ≠ 0) →
      ∀ b : Dart, (b ≠ 1 ∧ (b = 0 ↔ a = 1)) →
      ∀ c : Dart, (c ≠ 2 ∧ (c = 0 ↔ a = 2) ∧ (c = 1 ↔ b = 2)) →
      rest a b c := by decide +kernel
  exact check
    (r 0) (noFixed 0)
    (r 1) ⟨noFixed 1, paired 1 0⟩
    (r 2) ⟨noFixed 2, paired 2 0, paired 2 1⟩
    (r 3) ⟨noFixed 3, paired 3 0, paired 3 1, paired 3 2⟩
    (r 4) ⟨noFixed 4, paired 4 0, paired 4 1, paired 4 2, paired 4 3⟩
    (r 5) ⟨noFixed 5, paired 5 0, paired 5 1, paired 5 2, paired 5 3, paired 5 4⟩

def entry (r : Row) (i : Dart) : Dart := r[i.val]?.getD i
def face : Dart → Dart := entry [1, 2, 0, 4, 5, 3]
def turn (r : Row) (i : Dart) : Dart := face (entry r i)

def iter {X : Type} (f : X → X) : Nat → X → X
  | 0 => id
  | n+1 => f ∘ iter f n

/-- A cross-face pairing connects both oriented faces. -/
def valid (r : Row) : Bool :=
  decide (r.length = 6 ∧ (∀ i, entry r i ≠ i ∧ entry r (entry r i) = i) ∧
    ∃ i : Dart, i.val < 3 ∧ 3 ≤ (entry r i).val)

theorem fifteen :
    rows.length = 15 ∧ rows.Nodup ∧ rows.all valid = true ∧
    (∀ i, face (face (face i)) = i ∧ face i ≠ i) := by
  decide +kernel

def insertLength (k : Nat) : List Nat → List Nat
  | [] => [k]
  | i :: is => if k ≤ i then k :: i :: is else i :: insertLength k is

/-- Take the minimum dart of every cycle and record its first return time. -/
def lengths (r : Row) : List Nat :=
  let cycles := (List.finRange 6).filter fun i =>
    (List.range 6).all fun k => i ≤ iter (turn r) k i
  (cycles.map fun i =>
    (((List.range 6).map Nat.succ).find? fun k => iter (turn r) k i = i).getD 0).foldr insertLength []

theorem threeTypes :
    (rows.map lengths).count [1, 1, 4] = 9 ∧
    (rows.map lengths).count [2, 2, 2] = 3 ∧
    (rows.map lengths).count [6] = 3 := by
  decide +kernel

def pillow : Row := [3, 5, 4, 0, 2, 1]
def cones : Row := [3, 2, 1, 0, 5, 4]

theorem named :
    pillow ∈ rows ∧ cones ∈ rows ∧ lengths pillow = [2, 2, 2] ∧ lengths cones = [1, 1, 4] := by
  decide +kernel

def label : Dart → Dart := entry [0, 1, 2, 1, 0, 2]
def rotate : Dart → Dart := entry [1, 2, 0, 5, 3, 4]
def exchange : Dart → Dart := entry [3, 4, 5, 0, 1, 2]
def symmetries : List (Dart → Dart) :=
  [id, rotate, rotate ∘ rotate, exchange, rotate ∘ exchange, rotate ∘ rotate ∘ exchange]

def oriented (f : Dart → Dart) : Bool :=
  decide (∀ i j, f i = f j → i = j) &&
  decide (∀ i, f (face i) = face (f i) ∧ f (entry pillow i) = entry pillow (f i))

theorem sixActions :
    (∀ i j, label i = label j ↔ i = j ∨ turn pillow i = j) ∧
    symmetries.all oriented = true ∧
    symmetries.map (fun f => [label (f 0), label (f 1), label (f 2)]) =
      [[0,1,2], [1,2,0], [2,0,1], [1,0,2], [2,1,0], [0,2,1]] := by
  decide +kernel

#print axioms sizes
#print axioms signatures
#print axioms complete
#print axioms fifteen
#print axioms threeTypes
#print axioms named
#print axioms sixActions

end Surface180
