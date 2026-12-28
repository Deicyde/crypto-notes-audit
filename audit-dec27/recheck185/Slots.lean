import Std

/-! Characteristic two in arbitrary binary coordinates. -/
namespace Recheck185
abbrev V (I : Type) := I → Bool
variable {I : Type}

def add (a b : V I) : V I := fun i => a i != b i
local infixl:65 " +ᵥ " => add

theorem left_cancel (a b : V I) : a +ᵥ (a +ᵥ b) = b := by
  funext i
  simp only [add]
  cases a i <;> cases b i <;> decide

theorem ac (a b c : V I) : a +ᵥ (b +ᵥ c) = (a +ᵥ b) +ᵥ c := by
  funext i
  simp only [add]
  cases a i <;> cases b i <;> cases c i <;> decide

theorem commute (a b : V I) : a +ᵥ b = b +ᵥ a := by
  funext i
  simp only [add]
  cases a i <;> cases b i <;> decide

/-- At the two original-address slots, let p be the printed left side
and r be any replacement left side. The fourth coordinate is z. -/
theorem redistribute (p r z shifted : V I) :
    (r +ᵥ shifted) +ᵥ (p +ᵥ r +ᵥ z) = (p +ᵥ shifted) +ᵥ z := by
  funext i
  simp only [add]
  cases p i <;> cases r i <;> cases z i <;> cases shifted i <;> decide

/-- Adding an arbitrary function of the first three coordinates does
not change whether the fourth-coordinate trace vanishes identically.
This includes the zero scalar. -/
theorem zero_test {X : Type} [Nonempty X] (p : X → V I) (T : V I → Bool) :
    (∀ x z, T (p x +ᵥ z) = false) ↔ ∀ z, T z = false := by
  constructor
  · intro h z
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    simpa only [left_cancel] using h x (p x +ᵥ z)
  · exact fun h _ _ => h _

/-- The first trace slot now uses r in both systems. The third has
the same correction bit in both, by zero_test. -/
theorem match_third {X : Type} [Nonempty X] (p r : X → V I) (T : V I → Bool) :
    (∀ x z, T (p x +ᵥ r x +ᵥ z) = false) ↔ ∀ z, T z = false :=
  zero_test (fun x => p x +ᵥ r x) T

/-- A linear functional taking both nonzero shifts to one. -/
def IsLinear (f : V I → Bool) : Prop := ∀ x y, f (x +ᵥ y) = (f x != f y)

theorem functional (s t : V I) (hs : ∃ i, s i = true) (ht : ∃ i, t i = true) :
    ∃ f : V I → Bool, IsLinear f ∧ f s = true ∧ f t = true := by
  obtain ⟨i, si⟩ := hs
  obtain ⟨j, tj⟩ := ht
  by_cases ti : t i = true
  · exact ⟨fun x => x i, fun _ _ => rfl, si, ti⟩
  by_cases sj : s j = true
  · exact ⟨fun x => x j, fun _ _ => rfl, sj, tj⟩
  refine ⟨fun x => x i != x j, ?_, by simp [si, sj], by simp [ti, tj]⟩
  intro x y
  simp only [add]
  cases x i <;> cases x j <;> cases y i <;> cases y j <;> decide

/-- The same involution acts on every mask belonging to a slot. -/
def twist (v : V I) (f : V I → Bool) (x : V I) : V I :=
  if f x then x +ᵥ v else x

theorem linear_twist (v : V I) (f : V I → Bool) (hf : IsLinear f) (x y : V I) :
    twist v f (x +ᵥ y) = twist v f x +ᵥ twist v f y := by
  funext i
  simp only [twist, hf x y]
  cases f x <;> cases f y <;> simp [add] <;>
    cases x i <;> cases y i <;> cases v i <;> decide

theorem self_inverse (v : V I) (f : V I → Bool) (hf : IsLinear f) (hv : f v = false) (x : V I) :
    twist v f (twist v f x) = x := by
  by_cases a : f x = true
  · have b : f (x +ᵥ v) = true := by rw [hf, a, hv]; rfl
    simp only [twist, a, b, ↓reduceIte]
    rw [commute x v, commute (v +ᵥ x) v, left_cancel]
  · simp [twist, a]

structure LinearSwap (s t : V I) where
  T : V I → V I
  addT : ∀ x y, T (x +ᵥ y) = T x +ᵥ T y
  invT : ∀ x, T (T x) = x
  sends : T s = t

theorem make_swap (s t : V I) (hs : ∃ i, s i = true) (ht : ∃ i, t i = true) :
    Nonempty (LinearSwap s t) := by
  obtain ⟨f, hf, a, b⟩ := functional s t hs ht
  have hv : f (s +ᵥ t) = false := by rw [hf, a, b]; rfl
  exact ⟨⟨_, linear_twist (s +ᵥ t) f hf, self_inverse _ _ hf hv,
    by simp only [twist, a, ↓reduceIte, left_cancel]⟩⟩

variable {s t : V I} (e : LinearSwap s t)

/-- Move a base polynomial around the fixed target p. -/
def center (p x : V I) := p +ᵥ e.T (p +ᵥ x)

theorem undo_center (p x : V I) : center e p (center e p x) = x := by
  simp only [center, left_cancel, e.invT]

theorem center_fixed (p x : V I) : center e p x = p ↔ x = p := by
  have a : center e p p = p := by
    unfold center
    rw [e.addT]
    funext i
    simp only [add]
    cases p i <;> cases e.T p i <;> decide
  constructor
  · intro h
    rw [← undo_center e p x, h, a]
  · rintro rfl
    exact a

theorem center_add (p x y : V I) : center e p (x +ᵥ y) = center e p x +ᵥ e.T y := by
  unfold center
  rw [ac p x y, e.addT (p +ᵥ x) y, ac]

/-- A corner selects an arbitrary subset of the eight masks. -/
def offsets (a : List (V I)) : V I :=
  match a with
  | [] => fun _ => false
  | x :: xs => x +ᵥ offsets xs

theorem map_offsets (a : List (V I)) : e.T (offsets a) = offsets (a.map e.T) := by
  induction a with
  | nil =>
    have h : (fun _ : I => false) = s +ᵥ s := by funext i; simp [add]
    change e.T (fun _ => false) = fun _ => false
    rw [h, e.addT]
    funext i
    simp [add]
  | cons x xs ih =>
    simp only [offsets, List.map_cons, e.addT, ih]

def point (base shift : V I) (second : Bool) (a : List (V I)) : V I :=
  (if second then base +ᵥ shift else base) +ᵥ offsets a

/-- For one target p, the hit indicator of every corner is preserved,
on both original occurrences. No independence of corners is needed. -/
theorem hit (p x : V I) (second : Bool) (a : List (V I)) :
    point (center e p x) t second (a.map e.T) = p ↔ point x s second a = p := by
  rw [← center_fixed e p (point x s second a)]
  simp only [point, center_add, map_offsets]
  cases second <;> simp [center_add, e.sends]

/-- Recenter the block transposition at the target. In a consistency
pair, equality between the linked components survives reversal. -/
theorem linked (a b x y : V I) (h : x = y) :
    a +ᵥ (y +ᵥ b) = b +ᵥ (x +ᵥ a) := by
  subst y
  funext i
  simp only [add]
  cases a i <;> cases b i <;> cases x i <;> decide

#print axioms redistribute
#print axioms zero_test
#print axioms match_third
#print axioms functional
#print axioms linear_twist
#print axioms self_inverse
#print axioms make_swap
#print axioms undo_center
#print axioms center_fixed
#print axioms center_add
#print axioms map_offsets
#print axioms hit
#print axioms linked
end Recheck185
