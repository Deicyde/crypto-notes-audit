import Surface

namespace Surface180

section Flags

variable {T L C : Type}

/-- A lift's coordinate string is independent of the choice of filling. -/
def dataOf (t : T) (code : L → C) (filled : Bool) (x : L) := (t, filled, code x)

def dropFlag (a : T × Bool × C) : T × C := (a.1, a.2.2)

/-- For fixed t, suppose the two legal lifts of interest agree after filling,
but differ as punctured classes. The issue already arises on pairs whose
two flags are promised equal. -/
theorem matchingPromiseInsufficient (t : T) (code : L → C) (one x : L)
    (same : Bool → L → L → Prop)
    (closed : same true x one) (punctured : ¬same false x one) :
    ¬ ∃ test : (T × C) → (T × C) → Prop, ∀ b : Bool,
      test (dropFlag (dataOf t code b one)) (dropFlag (dataOf t code b x)) ↔ same b x one := by
  rintro ⟨test, agrees⟩
  exact punctured ((agrees false).mp ((agrees true).mpr closed))

/-- Even with the flag retained, the encoding of a single closed
class need not be unique. -/
theorem twoClosedCodes (t : T) (code : L → C) (one x : L)
    (same : Bool → L → L → Prop)
    (closed : same true x one) (punctured : ¬same false x one)
    (sound : code x = code one → same false x one) :
    same true x one ∧ dataOf t code true x ≠ dataOf t code true one := by
  refine ⟨closed, fun h => punctured (sound ?_)⟩
  exact congrArg (fun z : T × Bool × C => z.2.2) h

end Flags

section Words

variable {X P G C : Type}

def fixes (labelOf : X → P) (f : X → X) : Prop := ∀ x, labelOf (f x) = labelOf x

def prod (L : List (X → X)) : X → X := L.foldr (· ∘ ·) id

theorem prod_fixes (p : X → P) (L : List (X → X)) (all : ∀ f ∈ L, fixes p f) :
    fixes p (prod L) := by
  induction L with
  | nil => exact fun _ => rfl
  | cons f L ih =>
    intro x
    exact (all f (by simp) (prod L x)).trans (ih (fun g h => all g (by simp [h])) x)

/-- The list of local maps may depend on the starting cusp. -/
def LocalTrace (p : X → P) (f : X → X) : Prop :=
  ∀ x, ∃ L : List (X → X), (∀ g ∈ L, fixes p g) ∧ f x = prod L x

theorem local_fixes {p : X → P} {f : X → X} (trace : LocalTrace p f) : fixes p f := by
  intro x
  obtain ⟨L, all, eq⟩ := trace x
  rw [eq]
  exact prod_fixes p L all x

def signed (f inv : X → X) : Int → X → X
  | .ofNat k => iter f k
  | .negSucc k => iter inv (k+1)

theorem iter_fixes {p : X → P} {f : X → X} (hf : fixes p f) (k : Nat) :
    fixes p (iter f k) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => exact fun x => (hf (iter f k x)).trans (ih x)

theorem signed_fixes {p : X → P} {f inv : X → X} (hf : fixes p f)
    (hi : ∀ x, f (inv x) = x) (k : Int) : fixes p (signed f inv k) := by
  have hInv : fixes p inv := by
    intro x
    exact (hf (inv x)).symm.trans (congrArg p (hi x))
  cases k with
  | ofNat n => exact iter_fixes hf n
  | negSucc n => exact iter_fixes hInv (n+1)

/-- Abstract the premises of the two Spells constructors.
A letter is specified by a curve code and its signed integer exponent.
The inverse need only satisfy the displayed one-sided identity here. -/
inductive Word (curve : G → Prop) (encode : G → C) (twist : G → (X → X) → Prop) :
    List (C × Int) → (X → X) → Prop
  | nil : Word curve encode twist [] id
  | cons {g f inv w h} (k : Int) : curve g → twist g f → (∀ x, f (inv x) = x) →
      Word curve encode twist w h →
      Word curve encode twist ((encode g, k) :: w) (signed f inv k ∘ h)

variable {curve : G → Prop} {encode : G → C} {twist : G → (X → X) → Prop}
variable {w : List (C × Int)} {h : X → X}

theorem word_fixes (p : X → P)
    (traces : ∀ g f, curve g → twist g f → LocalTrace p f)
    (word : Word curve encode twist w h) : fixes p h := by
  induction word with
  | nil => exact fun _ => rfl
  | cons k legal tw hi _ ih =>
    intro x
    exact (signed_fixes (local_fixes (traces _ _ legal tw)) hi k _).trans (ih x)

theorem no_curves (none : ∀ g, ¬curve g) :
    Word curve encode twist w h ↔ w = [] ∧ h = id := by
  constructor
  · intro word
    cases word with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ legal _ _ _ => exact False.elim (none _ legal)
  · rintro ⟨rfl, rfl⟩
    exact .nil

end Words

#print axioms matchingPromiseInsufficient
#print axioms twoClosedCodes
#print axioms prod_fixes
#print axioms local_fixes
#print axioms iter_fixes
#print axioms signed_fixes
#print axioms word_fixes
#print axioms no_curves

end Surface180
