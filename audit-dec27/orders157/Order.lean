import Std

/-! Order selection for any eventual witness. The payload is carried along
    unchanged. "Good" can depend on the order, but cannot depend on the request. -/
namespace Orders157
variable {X : Type} {a : Nat → X} {size : X → Nat} {good : X → Prop} {b : Nat}

def Fits (x m : Nat) := m ≤ x ∧ x < m^3
def Valid (a : Nat → X) (size : X → Nat) (good : X → Prop) (b : Nat) :=
  ∀ y, b ≤ y → Fits y (size (a y)) ∧ good (a y)

def Available (a : Nat → X) (size : X → Nat) (b m y : Nat) :=
  b ≤ y ∧ size (a y) ≤ m^3

def Best (a : Nat → X) (size : X → Nat) (b m y : Nat) :=
  Available a size b m y ∧ ∀ z, Available a size b m z → size (a z) ≤ size (a y)

theorem cube_mono {m n : Nat} (h : m ≤ n) : m^3 ≤ n^3 := Nat.pow_le_pow_left h 3

theorem cap (ok : Valid a size good b) {m y : Nat} (av : Available a size b m y) :
    y < m^9 := by
  have h := (ok y av.1).1.2
  exact Nat.lt_of_lt_of_le h (by simpa only [← Nat.pow_mul] using cube_mono av.2)

theorem grow (ok : Valid a size good b) {m : Nat} (big : b ≤ m^3) :
    m < size (a (m^3)) ∧ Available a size b m (m^3) := by
  have h := (ok (m^3) big).1
  refine ⟨?_,big,h.1⟩
  exact Nat.lt_of_not_ge (fun ge => Nat.not_lt_of_ge (cube_mono ge) h.2)

/-- A finite scan, preferring the old candidate on ties. -/
def scan (a : Nat → X) (size : X → Nat) (b m : Nat) : Nat → Nat
  | 0 => m^3
  | n+1 =>
    let i := scan a size b m n
    if b ≤ n ∧ size (a n) ≤ m^3 ∧ size (a i) < size (a n) then n else i

theorem scanning (ok : Valid a size good b) {m : Nat} (big : b ≤ m^3) (n : Nat) :
    Available a size b m (scan a size b m n) ∧
    ∀ z, z < n → Available a size b m z → size (a z) ≤ size (a (scan a size b m n)) := by
  induction n with
  | zero => exact ⟨(grow ok big).2,fun _ h => by omega⟩
  | succ n ih =>
    rw [scan]
    split
    · next h =>
        refine ⟨⟨h.1,h.2.1⟩,fun z lt hz => ?_⟩
        by_cases e : z = n
        · exact e ▸ Nat.le_refl _
        · exact Nat.le_trans (ih.2 z (by omega) hz) (Nat.le_of_lt h.2.2)
    · next h =>
        refine ⟨ih.1,fun z lt hz => ?_⟩
        by_cases e : z = n
        · subst z
          exact Nat.le_of_not_gt (fun g => h ⟨hz.1,hz.2,g⟩)
        · exact ih.2 z (by omega) hz

theorem optimal (ok : Valid a size good b) {m : Nat} (big : b ≤ m^3) :
    Best a size b m (scan a size b m (m^9)) := by
  have h := scanning ok big (m^9)
  exact ⟨h.1, fun z hz => h.2 z (cap ok hz) hz⟩

theorem next_size (ok : Valid a size good b) {m y : Nat} (big : b ≤ m^3)
    (best : Best a size b m y) : m < size (a y) ∧ size (a y) ≤ m^3 ∧ good (a y) := by
  have h := grow ok big
  exact ⟨Nat.lt_of_lt_of_le h.1 (best.2 _ h.2),best.1.2,(ok _ best.1.1).2⟩

theorem jump (ok : Valid a size good b) {m y z : Nat} (big : b ≤ m^3)
    (one : Best a size b m y) (two : Best a size b (size (a y)) z) :
    m^3 < size (a z) := by
  have h := (next_size ok (Nat.le_trans big (cube_mono (Nat.le_of_lt (next_size ok big one).1))) two).1
  exact Nat.lt_of_not_ge (fun le => Nat.not_le_of_gt h (one.2 z ⟨two.1.1,le⟩))

theorem coverage (ok : Valid a size good b) {m x y : Nat} (big : b ≤ m^3)
    (best : Best a size b m y) (left : m^3 ≤ x) (right : x < size (a y)^3) :
    Fits x (size (a y)) ∧ good (a y) := by
  have h := next_size ok big best
  exact ⟨⟨Nat.le_trans h.2.1 left,right⟩,h.2.2⟩

theorem forced (ok : Valid a size good b) {m : Nat} (big : b ≤ m^3) :
    ∃ y, b ≤ y ∧ m < size (a y) ∧ size (a y) ≤ m^3 :=
  ⟨_,big,(grow ok big).1,(grow ok big).2.2⟩

theorem cannot_skip {m n : Nat} (wide : m^3 < n) (k : Nat) (gap : k ≤ m ∨ n ≤ k) :
    ¬ Fits (m^3) k := by
  intro hits
  rcases gap with lo|hi
  · exact Nat.not_lt_of_ge (cube_mono lo) hits.2
  · exact Nat.not_le_of_gt wide (Nat.le_trans hi hits.1)

/-- A competing chain of k available answers. Its last order is n.
    The first order must cover b^3 if it makes progress past b. -/
inductive Chain (a : Nat → X) (size : X → Nat) (b : Nat) : Nat → Nat → Prop
  | start : Chain a size b 0 b
  | next {k m y : Nat} : Chain a size b k m → Available a size b m y →
      Chain a size b (k+1) (size (a y))

def greedy (a : Nat → X) (size : X → Nat) (b : Nat) : Nat → Nat
  | 0 => b
  | k+1 =>
    let m := greedy a size b k
    size (a (scan a size b m (m^9)))

theorem rising (ok : Valid a size good b) (start : b ≤ b^3) (k : Nat) :
    b ≤ (greedy a size b k)^3 ∧ greedy a size b k < greedy a size b (k+1) := by
  induction k with
  | zero => exact ⟨start,(next_size ok start (optimal ok start)).1⟩
  | succ k ih =>
    have big := Nat.le_trans ih.1 (cube_mono (Nat.le_of_lt ih.2))
    exact ⟨big,(next_size ok big (optimal ok big)).1⟩

theorem stays_ahead (ok : Valid a size good b) (start : b ≤ b^3) {k m : Nat}
    (path : Chain a size b k m) : m ≤ greedy a size b k := by
  induction path with
  | start => exact Nat.le_refl _
  | @next k n y _ av ih =>
    have best := optimal ok (rising ok start k).1
    exact best.2 y ⟨av.1,Nat.le_trans av.2 (cube_mono ih)⟩

theorem greedy_two (ok : Valid a size good b) (start : b ≤ b^3) (k : Nat) :
    (greedy a size b k)^3 < greedy a size b (k+2) :=
  jump ok (rising ok start k).1 (optimal ok (rising ok start k).1)
    (optimal ok (rising ok start (k+1)).1)

#print axioms rising
#print axioms stays_ahead
#print axioms greedy_two
#print axioms cap
#print axioms grow
#print axioms scanning
#print axioms optimal
#print axioms next_size
#print axioms jump
#print axioms coverage
#print axioms forced
#print axioms cannot_skip
end Orders157
