import Std

/- Independent checks for Note 155. Use a pair (side, index) for a
   variable. The two sides are two strings of bits. -/
namespace Minima

abbrev Bit := Bool × Nat
abbrev Input := Bit → Bool
abbrev Word := Nat → Bool

def same (m : Nat) (x : Input) : Prop := ∀ i < m, x (false,i) = x (true,i)
def sameAll (x : Input) : Prop := ∀ i, x (false,i) = x (true,i)
def tail (x : Input) : Prop := ∀ n, ∃ i ≥ n, x (false,i) = true

def changed (j : Bit) (b : Bool) : Input := fun k => if k = j then !b else b

theorem one_bit_breaks (m i : Nat) (side b : Bool) (hi : i < m) :
    ¬ same m (changed (side,i) b) := by
  intro h
  have bad := h i hi
  cases side <;> cases b <;> simp [changed] at bad

-- Any decision that depends only on a collection of labelled
-- coordinates must read every one of the 2m coordinates.
theorem must_read (m i : Nat) (side : Bool) (hi : i < m)
    {E : Type} (label : E → Bit)
    (decision : ∀ x y, (∀ e, x (label e) = y (label e)) → (same m x ↔ same m y)) :
    ∃ e, label e = (side,i) := by
  apply Classical.byContradiction
  intro miss
  have h := decision (fun _ => false) (changed (side,i) false)
    (fun e => by simp [changed, show label e ≠ (side,i) from fun h => miss ⟨e,h⟩])
  exact one_bit_breaks m i side false hi (h.mp (fun _ _ => rfl))

-- If adding available labels preserves acceptance, both polarities of
-- every bit must occur. Unlabelled items are always present.
theorem both_labels (m i : Nat) (side b : Bool) (hi : i < m)
    {E : Type} (label : E → Bit × Bool)
    (mono : ∀ x y : Input, (∀ e, x (label e).1 = (label e).2 →
      y (label e).1 = (label e).2) → same m x → same m y) :
    ∃ e, label e = ((side,i),b) := by
  apply Classical.byContradiction
  intro miss
  apply one_bit_breaks m i side b hi
  refine mono (fun _ => b) (changed (side,i) b) ?_ (fun _ _ => rfl)
  intro e available
  have h : (label e).1 ≠ (side,i) :=
    fun j => miss ⟨e, Prod.ext j available.symm⟩
  simpa [changed, h] using available

-- The n-th pair of coordinates lies outside the first n pairs.
theorem no_prefix (n : Nat) :
    ∃ x y : Input, (∀ p : Bit, p.2 < n → x p = y p) ∧ sameAll x ∧ ¬ sameAll y := by
  refine ⟨fun _ => false, changed (false,n) false, ?_, fun _ => rfl, ?_⟩
  · intro p hp
    have h : p ≠ (false,n) := by intro h; rw [h] at hp; exact Nat.lt_irrefl _ hp
    simp [changed, h]
  · intro h
    simpa [changed] using h n

theorem tail_unchanged (n : Nat) (x y : Input) (h : ∀ i ≥ n, x (false,i) = y (false,i)) :
    tail x ↔ tail y := by
  constructor
  · intro hx b
    obtain ⟨i,hi,val⟩ := hx (max n b)
    exact ⟨i, by omega, (h i (by omega)).symm.trans val⟩
  · intro hy b
    obtain ⟨i,hi,val⟩ := hy (max n b)
    exact ⟨i, by omega, (h i (by omega)).trans val⟩

theorem tail_no_prefix (n : Nat) :
    ∃ x y : Input, (∀ p : Bit, p.2 < n → x p = y p) ∧ ¬ tail x ∧ tail y := by
  refine ⟨fun _ => false, fun p => decide (n ≤ p.2), ?_, ?_, ?_⟩
  · intro p hp
    simp [Nat.not_le_of_gt hp]
  · intro h
    obtain ⟨_,_,bad⟩ := h 0
    exact Bool.false_ne_true bad
  · intro b
    exact ⟨max n b, by omega, by simp [Nat.le_max_left]⟩

-- An infinite equality matrix has no cover by finitely many rectangles.
-- Choose a witness on each rectangle that meets the diagonal, then
-- construct a string differing from all chosen witnesses.
theorem no_cover (n : Nat) (R C : Fin n → Word → Prop) :
    ¬ ∀ x y : Word, x = y ↔ ∃ i, R i x ∧ C i y := by
  classical
  intro cover
  let W (i : Fin n) : Word :=
    if h : ∃ x, R i x ∧ C i x then Classical.choose h else fun _ => false
  let z : Word := fun j => if h : j < n then !(W ⟨j,h⟩ j) else false
  obtain ⟨i, ri, ci⟩ := (cover z z).mp rfl
  have meets : ∃ x, R i x ∧ C i x := ⟨z, ri, ci⟩
  have inC : C i (W i) := by
    rw [show W i = Classical.choose meets by simp [W, meets]]
    exact (Classical.choose_spec meets).2
  have eq := congrFun ((cover z (W i)).mpr ⟨i,ri,inC⟩) i.val
  simp [z] at eq

theorem no_row_list (n : Nat) (rows : Fin n → Word → Prop) :
    ¬ ∀ x : Word, ∃ i, ∀ y, x = y ↔ rows i y := by
  intro all
  apply no_cover n (fun i x => ∀ y, x = y ↔ rows i y) rows
  intro x y
  constructor
  · intro eq
    obtain ⟨i, hi⟩ := all x
    exact ⟨i, hi, (hi y).mp eq⟩
  · rintro ⟨i, hi, h⟩
    exact (hi y).mpr h

theorem three_patterns : 2^25 < 3^16 := by decide

#print axioms must_read
#print axioms both_labels
#print axioms no_prefix
#print axioms tail_unchanged
#print axioms tail_no_prefix
#print axioms no_cover
#print axioms no_row_list
#print axioms three_patterns
end Minima
