import Std
namespace Slots139

variable {P A : Type} [DecidableEq P] [DecidableEq A]

-- Addresses carry their list index. The input table is not assumed injective.
def Single (a : P → A) (i : P) := ∀ j, a j = a i → j = i

def Moves (g : P → P) (sel : P → Prop) : Prop :=
  (∀ i j, g i = g j → i = j) ∧ (∀ i, ∃ j, g j = i) ∧ ∀ i, ¬ sel i → g i = i

omit [DecidableEq P] [DecidableEq A] in
theorem stays {g : P → P} {sel : P → Prop} (mv : Moves g sel) :
    ∀ i, sel (g i) ↔ sel i := by
  intro i
  constructor
  · intro h
    exact Classical.byContradiction (fun no => no ((mv.2.2 i no) ▸ h))
  · intro h
    apply Classical.byContradiction
    intro no
    exact no ((mv.1 (g i) i (mv.2.2 (g i) no)).symm ▸ h)

omit [DecidableEq P] [DecidableEq A] in
theorem mask {a : P → A} {g : P → P} {sel : P → Prop} (mv : Moves g sel)
    (sing : ∀ i, sel i → Single a i) (i : P) :
    Single (a ∘ g) i ↔ Single a i := by
  by_cases h : sel i
  · exact iff_of_true (fun j e => mv.1 _ _ (sing (g i) ((stays mv i).mpr h) (g j) e)) (sing i h)
  · have fix := mv.2.2 i h
    constructor
    · intro e j hj
      obtain ⟨u, rfl⟩ := mv.2.1 j
      have eq := e u (by simp [Function.comp, fix, hj])
      exact (congrArg g eq).trans fix
    · intro e j hj
      exact mv.1 _ _ ((e (g j) (by simpa [Function.comp, fix] using hj)).trans fix.symm)

omit [DecidableEq P] [DecidableEq A] in
theorem buckets {a : P → A} {g : P → P} {sel : P → Prop} {B : Type} (prefixOf : A → B)
    (mv : Moves g sel) (within : ∀ i, sel i → prefixOf (a (g i)) = prefixOf (a i)) (i : P) :
    prefixOf ((a ∘ g) i) = prefixOf (a i) := by
  by_cases h : sel i
  · exact within i h
  · simp [mv.2.2 i h]

omit [DecidableEq P] [DecidableEq A] in
theorem untouched {a : P → A} {sel : P → Prop}
    (sing : ∀ i, sel i → Single a i) (i : P) (h : ¬sel i) :
    ¬ ∃ j, sel j ∧ a j = a i := by
  rintro ⟨j,hj,e⟩
  exact h ((sing j hj i e.symm).symm ▸ hj)

-- One bit of a selected Y word is stored at the old address of its position.
def place (a : P → A) (sel : P → Prop) [DecidablePred sel]
    (f : P → Bool) (frozen : A → Bool) (decoder : A → P) (z : A) :=
  if sel (decoder z) ∧ a (decoder z) = z then f (decoder z) else frozen z

omit [DecidableEq P] in
theorem read_selected {a : P → A} {g : P → P} {sel : P → Prop} [DecidablePred sel]
    (mv : Moves g sel) (decoder : A → P) (dec : ∀ j, sel j → decoder (a j) = j)
    (f : P → Bool) (frozen : A → Bool) (i : P) (h : sel i) :
    place a sel f frozen decoder ((a ∘ g) i) = f (g i) := by
  have s := (stays mv i).mpr h
  simp [Function.comp, place, dec _ s, s]

omit [DecidableEq P] in
theorem read_other {a : P → A} {g : P → P} {sel : P → Prop} [DecidablePred sel]
    (mv : Moves g sel) (sing : ∀ j, sel j → Single a j)
    (decoder : A → P) (f : P → Bool) (frozen : A → Bool) (i : P) (h : ¬ sel i) :
    place a sel f frozen decoder ((a ∘ g) i) = frozen (a i) := by
  simp only [Function.comp_apply, mv.2.2 i h, place]
  exact ite_eq_right (fun bad => untouched sing i h ⟨_,bad⟩)

def parity {T : Type} (r : T → Bool) (xs : List T) : Bool :=
  (xs.map r).foldr Bool.xor false

theorem split_bits {T : Type} (xs : List T) (r core extra : T → Bool)
    (h : ∀ i, r i = (core i ^^ extra i)) :
    parity r xs = (parity core xs ^^ parity extra xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold parity at *
    simp only [List.map_cons, List.foldr_cons, ih, h x]
    generalize core x = c
    generalize extra x = e
    generalize List.foldr Bool.xor false (List.map core xs) = u
    generalize List.foldr Bool.xor false (List.map extra xs) = v
    cases c <;> cases e <;> cases u <;> cases v <;> rfl

#print axioms stays
#print axioms mask
#print axioms buckets
#print axioms untouched
#print axioms read_selected
#print axioms read_other
#print axioms split_bits
end Slots139
