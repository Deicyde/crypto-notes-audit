import Std

namespace Layers178

variable {V : Type}

def EqualCols (X : V → V → Bool) (R : V → Prop) (b c : V) : Prop :=
  ∀ a, R a → X a b = X a c

def Fresh (X : V → V → Bool) (R : V → Prop) (b : V) : Prop :=
  ¬ R b ∧ ∃ a, R a ∧ X a b = true

def Fixes (R : V → Prop) (p : V → V) : Prop := ∀ i, R i → p i = i

def Preserves (X : V → V → Bool) (R : V → Prop) (p : V → V) : Prop :=
  ∀ a, R a → ∀ b, X (p a) (p b) = X a b

def Inj (p : V → V) := ∀ a b, p a = p b → a = b

variable {X : V → V → Bool} {R : V → Prop} {p : V → V} {a b c : V}

theorem fixes_iff (h : Fixes R p) :
    Preserves X R p ↔ ∀ i, EqualCols X R i (p i) := by
  constructor
  · intro e i j hj
    simpa only [h j hj] using (e j hj i).symm
  · intro e j hj i
    rw [h j hj]
    exact (e i j hj).symm

theorem old_or_new (inj : Inj p) (h : Fixes R p) (e : Preserves X R p)
    (hb : Fresh X R b) : Fresh X R (p b) := by
  obtain ⟨no, a, ha, edge⟩ := hb
  exact ⟨fun bad => no ((inj (p b) b (h (p b) bad)) ▸ bad),
    a, ha, (((fixes_iff h).mp e b a ha).symm.trans edge)⟩

theorem shares_neighbor (hb : Fresh X R b) :
    ∃ a, R a ∧ ∀ c, EqualCols X R b c → X a c = true := by
  obtain ⟨_,a,ha,h⟩ := hb
  exact ⟨a,ha,fun _ e => (e a ha).symm.trans h⟩

theorem distant (hb : ¬ R b) (hc : ¬ R c)
    (nb : ¬ Fresh X R b) (nc : ¬ Fresh X R c) : EqualCols X R b c := by
  intro i hi
  have eb : X i b ≠ true := fun e => nb ⟨hb,i,hi,e⟩
  have ec : X i c ≠ true := fun e => nc ⟨hc,i,hi,e⟩
  cases e : X i b <;> cases f : X i c <;> simp_all

section
variable [DecidableEq V]

def swap (b c i : V) : V := if i = b then c else if i = c then b else i

theorem involution (b c i : V) : swap b c (swap b c i) = i := by
  unfold swap
  grind

theorem fixes_swap (hb : ¬ R b) (hc : ¬ R c) : Fixes R (swap b c) := by
  intro j hj
  have h₁ : j ≠ b := fun e => hb (e ▸ hj)
  have h₂ : j ≠ c := fun e => hc (e ▸ hj)
  simp [swap, h₁, h₂]

theorem swap_exact (hb : ¬ R b) (hc : ¬ R c) :
    Preserves X R (swap b c) ↔ EqualCols X R b c := by
  rw [fixes_iff (fixes_swap hb hc)]
  constructor
  · intro h
    simpa [swap] using h b
  · intro h i j hj
    unfold swap
    split
    · subst i
      exact h j hj
    · split
      · subst i
        exact (h j hj).symm
      · rfl

-- The prior group H is used only through its free transpositions.
theorem orbit (H : (V → V) → Prop)
    (free : ∀ i j, ¬ R i → ¬ R j → H (swap i j))
    (hb : ¬ R b) (hc : ¬ R c) :
    (∃ f, H f ∧ Fixes R f ∧ Preserves X R f ∧ f b = c) ↔ EqualCols X R b c := by
  constructor
  · rintro ⟨f,_,fix,keep,rfl⟩
    exact (fixes_iff fix).mp keep b
  · exact fun e => ⟨swap b c, free b c hb hc, fixes_swap hb hc,
      (swap_exact hb hc).mpr e, by simp [swap]⟩

end

#print axioms fixes_iff
#print axioms old_or_new
#print axioms shares_neighbor
#print axioms distant
#print axioms involution
#print axioms fixes_swap
#print axioms swap_exact
#print axioms orbit

end Layers178
