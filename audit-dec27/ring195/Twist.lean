import Ring

/-!
The connected two-copy example in finding 55.
First erase exactly one grid location, at every angle. All remaining
links preserve the copy label. Then restore these equations with the
labels exchanged at just one angle. Two interpolated tables must agree
at the erased location. The remaining entries are all free.
-/
namespace Audit195.Twist
open Audit195.Ring

abbrev I := Fin 17
abbrev Data (F : Type) := I → I → F

variable {X Y F : Type} {n : Nat} [NeZero n]
  {R : (Y → F) → Prop} {C : (X → F) → Prop}

/-- The seed grid used for recording data includes the switch at (0,0).
The auxiliary samples used for propagation will avoid it. -/
structure Chart (R : (Y → F) → Prop) (C : (X → F) → Prop) where
  xs : I → X
  ys : I → Y
  x_unique : Separates C xs
  y_unique : Separates R ys
  extend : Data F → X → Y → F
  rows : ∀ p x, R (extend p x)
  cols : ∀ p y, C (fun x => extend p x y)
  record : ∀ p i l, extend p (xs i) (ys l) = p i l

def erased (n : Nat) (ax : X → Prop) (ay : Y → Prop) (x₀ : X) (y₀ : Y) :
    Cover X Y Bool n where
  ax := ax
  ay := ay
  available x y := x ≠ x₀ ∨ y ≠ y₀
  link _ _ _ b := b
  one _ _ _ := fun _ _ e => e
  onto _ _ _ := fun b => ⟨b,rfl⟩

variable (D : Chart R C) (ax : X → Prop) (ay : Y → Prop)

abbrev Base (n : Nat) := erased n ax ay (D.xs 0) (D.ys 0)
abbrev Loose (n : Nat) := Word (Base D ax ay n) R C

/-- Any pair of seed arrays gives an assignment before the restoration. -/
def repeatPair (n : Nat) (p : Bool → Data F) : Loose D ax ay n where
  row x _ b := D.extend (p b) x
  col y _ b x := D.extend (p b) x y
  rows x _ b := D.rows (p b) x
  cols y _ b := D.cols (p b) y
  straight _ _ _ _ _ _ := rfl
  crossing _ _ _ _ _ _ := rfl

def read (u : Loose D ax ay n) (b : Bool) : Data F :=
  fun i l => u.row (D.xs i) 0 b (D.ys l)

theorem read_repeat (p : Bool → Data F) :
    read D ax ay (repeatPair D ax ay n p) = p := by
  funext b i l
  exact D.record (p b) i l

/-- Although the recorded grid contains the exceptional location,
the auxiliary samples T use only available straight matchings. -/
theorem repeat_read (T : Samples (Base D ax ay n) R C I I) (u : Loose D ax ay n) :
    repeatPair D ax ay n (read D ax ay u) = u := by
  apply restrictRows_injective T D.xs D.ys D.x_unique D.y_unique
  funext i l b
  exact D.record (read D ax ay u b) i l

/-- The erased location is in B × B, so it does not advance the angle. -/
def Restored (switch : Fin n) (u : Loose D ax ay n) : Prop :=
  ∀ j b, u.col (D.ys 0) j b (D.xs 0) =
    u.row (D.xs 0) j (if j = switch then !b else b) (D.ys 0)

def Match (p : Bool → Data F) : Prop := p false 0 0 = p true 0 0

omit [NeZero n] in
theorem restored_iff (switch : Fin n) (p : Bool → Data F) :
    Restored D ax ay switch (repeatPair D ax ay n p) ↔ Match p := by
  change (∀ j b, D.extend (p b) (D.xs 0) (D.ys 0) =
    D.extend (p (if j = switch then !b else b)) (D.xs 0) (D.ys 0)) ↔ _
  simp only [D.record]
  constructor
  · intro h
    have e := h switch false
    rw [ite_eq_left (rfl : switch = switch)] at e
    exact e
  · intro h j b
    by_cases eq : j = switch
    · rw [ite_eq_left eq]
      cases b
      · exact h
      · exact Eq.symm h
    · rw [ite_eq_right eq]

/-- One value, p true 0 0, can be recovered by copying p false 0 0. -/
abbrev Slot := {s : Bool × I × I // s ≠ (true, 0, 0)}

def fill (v : Slot → F) (b : Bool) (i l : I) : F :=
  if h : (b,i,l) = (true,(0 : I),(0 : I)) then v ⟨(false,0,0), by decide⟩
  else v ⟨(b,i,l),h⟩

def drop (p : Bool → Data F) (s : Slot) : F := p s.val.1 s.val.2.1 s.val.2.2

theorem match_fill (v : Slot → F) : Match (fill v) := by rfl

theorem drop_fill (v : Slot → F) : drop (fill v) = v := by
  funext s
  rcases s with ⟨⟨b,i,l⟩,h⟩
  exact dite_eq_right h

theorem fill_drop (p : Bool → Data F) (h : Match p) : fill (drop p) = p := by
  funext b i l
  unfold fill
  split
  next eq =>
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
    exact h
  next => rfl

def encode (switch : Fin n) (v : Slot → F) :
    {u : Loose D ax ay n // Restored D ax ay switch u} :=
  ⟨repeatPair D ax ay n (fill v), (restored_iff D ax ay switch _).mpr (match_fill v)⟩

def decode (switch : Fin n) (u : {u : Loose D ax ay n // Restored D ax ay switch u}) : Slot → F :=
  drop (read D ax ay u.val)

theorem decode_encode (switch : Fin n) (v : Slot → F) :
    decode D ax ay switch (encode D ax ay switch v) = v := by
  change drop (read D ax ay (repeatPair D ax ay n (fill v))) = v
  rw [read_repeat, drop_fill]

theorem encode_decode (T : Samples (Base D ax ay n) R C I I)
    (switch : Fin n) (u : {u : Loose D ax ay n // Restored D ax ay switch u}) :
    encode D ax ay switch (decode D ax ay switch u) = u := by
  have pair := repeat_read D ax ay T u.val
  have same : Match (read D ax ay u.val) :=
    (restored_iff D ax ay switch _).mp (pair.symm ▸ u.property)
  apply Subtype.ext
  change repeatPair D ax ay n (fill (drop (read D ax ay u.val))) = u.val
  rw [fill_drop _ same, pair]

theorem parameters (T : Samples (Base D ax ay n) R C I I) (switch : Fin n) :
    Function.Injective (encode D ax ay switch) ∧ Function.Surjective (encode D ax ay switch) := by
  constructor
  · intro v w eq
    exact (decode_encode D ax ay switch v).symm.trans
      ((congrArg (decode D ax ay switch) eq).trans (decode_encode D ax ay switch w))
  · exact fun u => ⟨decode D ax ay switch u, encode_decode D ax ay T switch u⟩

#print axioms read_repeat
#print axioms repeat_read
#print axioms restored_iff
#print axioms match_fill
#print axioms drop_fill
#print axioms fill_drop
#print axioms decode_encode
#print axioms encode_decode
#print axioms parameters
end Audit195.Twist
