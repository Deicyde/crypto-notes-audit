import Boundary

/-! One fixed owner per bit. Nothing here assumes that a bit actually
represents an equation, or even that the output is an LP circuit. -/
namespace Full176
variable {X Y I V : Type} {bad : V → X → Y → Prop}
    {P : X → I → Bool} {N : Y → I → Bool} {owner : I → V}

def Detects (bad : V → X → Y → Prop) (P : X → I → Bool) (N : Y → I → Bool)
    (owner : I → V) : Prop :=
  ∀ i x y, P x i = true → N y i = false → bad (owner i) x y

def Separated (P : X → I → Bool) (N : Y → I → Bool) : Prop :=
  ∀ x y, ∃ i, P x i = true ∧ N y i = false

def Incomparable (a b : I → Bool) : Prop := ¬Below a b ∧ ¬Below b a

theorem separated_of_truth (H : I → Y → Bool) (pos : ∀ x, ¬Negative H (P x))
    (neg : ∀ y, Negative H (N y)) : Separated P N := by
  intro x y
  obtain ⟨w,good⟩ := neg y
  apply Classical.byContradiction; intro none
  apply pos x
  refine ⟨w,fun i yes => good i ?_⟩
  cases e : N y i with
  | true => rfl
  | false => exact False.elim (none ⟨i,yes,e⟩)

theorem rows (leaf : Detects bad P N owner) (sep : Separated P N)
    {x x' : X} (different : ∃ y, ∀ v, bad v x y → ¬bad v x' y) :
    Incomparable (P x) (P x') := by
  obtain ⟨y,no⟩ := different
  obtain ⟨i,hi,ni⟩ := sep x y
  obtain ⟨j,hj,nj⟩ := sep x' y
  exact ⟨fun le => no _ (leaf i x y hi ni) (leaf i x' y (le i hi) ni),
         fun le => no _ (leaf j x y (le j hj) nj) (leaf j x' y hj nj)⟩

theorem columns (leaf : Detects bad P N owner) (sep : Separated P N)
    {y y' : Y} (different : ∃ x, ∀ v, bad v x y → ¬bad v x y') :
    Incomparable (N y) (N y') := by
  obtain ⟨x,no⟩ := different
  have missing {a b : I → Bool} {i : I} (le : Below a b) (zero : b i = false) : a i = false := by
    cases e : a i with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (zero.symm.trans (le i e)))
  obtain ⟨i,hi,ni⟩ := sep x y
  obtain ⟨j,hj,nj⟩ := sep x y'
  exact ⟨fun le => no _ (leaf j x y hj (missing le nj)) (leaf j x y' hj nj),
         fun le => no _ (leaf i x y hi ni) (leaf i x y' hi (missing le ni))⟩

/-- Choosing one index per distinct signature now gives an injection.
This statement can be applied to rows or to columns. -/
theorem injective_of_incomparable {A : Type} {f : A → I → Bool}
    (h : ∀ a b, a ≠ b → Incomparable (f a) (f b)) : Function.Injective f := by
  intro a b eq
  apply Classical.byContradiction; intro ne
  exact (h a b ne).1 (fun i ha => eq ▸ ha)

#print axioms separated_of_truth
#print axioms rows
#print axioms columns
#print axioms injective_of_incomparable
end Full176
