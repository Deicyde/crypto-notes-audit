import Std

namespace Directed178

variable {V : Type}

inductive Reach (X : V → V → Bool) (v : V) : V → Prop where
  | root : Reach X v v
  | step {a b : V} : Reach X v a → X a b = true → Reach X v b

variable {X Y : V → V → Bool} {g : V → V} {v w z : V}

theorem chain {a b c : V} (h : Reach X a b) (p : Reach X b c) : Reach X a c := by
  induction p with
  | root => exact h
  | step _ edge ih => exact .step ih edge

def Rooted (X Y : V → V → Bool) (g : V → V) (v z : V) : Prop :=
  g v = z ∧ ∀ a, Reach X v a → ∀ b, Y (g a) (g b) = X a b

def Matched (X Y : V → V → Bool) (g : V → V) (v w : V) : Prop :=
  (∀ a, Reach Y w (g a) ↔ Reach X v a) ∧
  ∀ a, Reach X v a → ∀ b, Reach X v b → Y (g a) (g b) = X a b

def Bij (g : V → V) : Prop := (∀ a b, g a = g b → a = b) ∧ ∀ b, ∃ a, g a = b

theorem maps_reach (bij : Bij g) (h : Rooted X Y g v z) (b : V) :
    Reach Y z (g b) ↔ Reach X v b := by
  constructor
  · intro p
    generalize e : g b = t at p
    induction p generalizing b with
    | root => rw [bij.1 b v (e.trans h.1.symm)]; exact .root
    | @step a c _ edge ih =>
      obtain ⟨u, hu⟩ := bij.2 a
      have seen := ih u hu
      apply Reach.step seen
      rw [← h.2 u seen b, hu, e]
      exact edge
  · intro p
    induction p with
    | root => rw [h.1]; exact .root
    | step p edge ih => exact .step ih ((h.2 _ p _).trans edge)

theorem all_columns (h : Matched X Y g v w) : Rooted X Y g v (g v) := by
  refine ⟨rfl, fun a ha b => ?_⟩
  by_cases hb : Reach X v b
  · exact h.2 a ha b hb
  · have h₁ : X a b ≠ true := fun e => hb (.step ha e)
    have h₂ : Y (g a) (g b) ≠ true := fun e => hb ((h.1 b).mp (.step ((h.1 a).mpr ha) e))
    cases ex : X a b <;> cases ey : Y (g a) (g b) <;> simp_all

theorem exact_filter (bij : Bij g) :
    Matched X Y g v w ↔
      ∃ z, (∀ a, Reach Y z a ↔ Reach Y w a) ∧ Rooted X Y g v z := by
  constructor
  · intro h
    refine ⟨g v, fun a => ?_, all_columns h⟩
    obtain ⟨b,rfl⟩ := bij.2 a
    exact (maps_reach bij (all_columns h) b).trans (h.1 b).symm
  · rintro ⟨z, eq, h⟩
    exact ⟨fun a => (eq _).symm.trans (maps_reach bij h a), fun a ha b _ => h.2 a ha b⟩

theorem componentwise (bij : Bij g) :
    (∀ v, ∃ w, Matched X Y g v w) ↔ ∀ a b, Y (g a) (g b) = X a b := by
  constructor
  · intro h a b
    obtain ⟨_, h⟩ := h a
    exact (all_columns h).2 a .root b
  · intro h a
    exact ⟨g a, (exact_filter bij).mpr ⟨g a, fun _ => Iff.rfl, rfl, fun u _ => h u⟩⟩

def Reversible (Y : V → V → Bool) := ∀ a b, Reach Y a b → Reach Y b a

def DisjointReaches (Y : V → V → Bool) :=
  ∀ a b c, Reach Y a c → Reach Y b c → ∀ t, Reach Y a t ↔ Reach Y b t

theorem disjoint_iff : DisjointReaches Y ↔ Reversible Y := by
  constructor
  · exact fun h a b p => (h a b b p .root a).mp .root
  · intro h a b c p q t
    exact ⟨chain (chain q (h a c p)), chain (chain p (h b c q))⟩

def Unfiltered (Y : V → V → Bool) : Prop :=
  ∀ X g v w z, Bij g → Reach Y w z → Rooted X Y g v z → Matched X Y g v w

theorem unfiltered_iff : Unfiltered Y ↔ Reversible Y := by
  constructor
  · intro h a b p
    have m := h Y id b a b ⟨fun _ _ e => e, fun x => ⟨x,rfl⟩⟩ p ⟨rfl, fun _ _ _ => rfl⟩
    exact (m.1 a).mp .root
  · intro rev X g v w z bij p h
    exact (exact_filter bij).mpr ⟨z, fun _ => ⟨chain p, chain (rev w z p)⟩, h⟩

def arc (x y : Bool) := (!x) && y

theorem arc_failure :
    Rooted arc arc id true true ∧ Reach arc false true ∧ ¬ Matched arc arc id true false := by
  refine ⟨⟨rfl, fun _ _ _ => rfl⟩, .step .root rfl, fun h => ?_⟩
  have p : Reach arc true false := (h.1 false).mp .root
  have only (b : Bool) (q : Reach arc true b) : b = true := by
    induction q with
    | root => rfl
    | step _ e ih => simp [arc, ih] at e
  exact Bool.false_ne_true (only false p)

#print axioms chain
#print axioms maps_reach
#print axioms all_columns
#print axioms exact_filter
#print axioms componentwise
#print axioms disjoint_iff
#print axioms unfiltered_iff
#print axioms arc_failure

end Directed178
