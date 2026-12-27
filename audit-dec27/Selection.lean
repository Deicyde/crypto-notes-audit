import Std

/-! Logical core of the size case of note 187, independent of Mathlib.
The index function is arbitrary. A family may select a different object at
every input length. There is no operation on machines or on oracles here. -/

namespace Selection

variable {A : Nat → Type} {B : Type}
  (cheap good : ∀ n, A n → Prop) (budget : B → Prop)
  (wins : B → Nat → Prop) (link : Nat → Nat)

def Affordable (a : ∀ n, A n) : Prop :=
  ∃ k, ∀ n ≥ k, cheap n (a n)

def Transfer : Prop :=
  ∀ a, Affordable cheap a → ∃ b, budget b ∧
    ∃ k, ∀ N ≥ k, good (link N) (a (link N)) → wins b N

def Common : Prop :=
  ∃ b, budget b ∧ ∃ k, ∀ N ≥ k, ∀ a,
    cheap (link N) a → good (link N) a → wins b N

/-- The same family is as good as the best affordable choice simultaneously
at every length. There is no algorithmic requirement on the selection. -/
theorem select (feasible : ∃ a, Affordable cheap a) :
    ∃ a, Affordable cheap a ∧ ∀ n, (∃ u, cheap n u ∧ good n u) → good n (a n) := by
  classical
  obtain ⟨fallback,k,ok⟩ := feasible
  let a : ∀ n, A n := fun n =>
    if h : ∃ u, cheap n u ∧ good n u then h.choose else fallback n
  have selected (n) (h : ∃ u, cheap n u ∧ good n u) : cheap n (a n) ∧ good n (a n) := by
    dsimp only [a]
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨a,⟨k,?_⟩,fun n h => (selected n h).2⟩
  intro n hn
  by_cases h : ∃ u, cheap n u ∧ good n u
  · exact (selected n h).1
  · dsimp only [a]
    rw [dite_eq_right h]
    exact ok n hn

/-- One cutoff is enough, even if link does not escape to infinity. -/
theorem common_of_transfer (h : Transfer cheap good budget wins link)
    (feasible : ∃ a, Affordable cheap a) : Common cheap good budget wins link := by
  obtain ⟨a,cost,covers⟩ := select cheap good feasible
  obtain ⟨b,small,k,works⟩ := h a cost
  exact ⟨b,small,k,fun N hN u hu su => works N hN (covers _ ⟨u,hu,su⟩)⟩

/-- Escape is needed in this direction to get past the finitely many
lengths where the incoming family might exceed its local budget. -/
theorem characterization (escapes : ∀ k, ∃ m, ∀ N ≥ m, k ≤ link N) :
    Transfer cheap good budget wins link ↔
      ((∃ a, Affordable cheap a) → Common cheap good budget wins link) := by
  refine ⟨common_of_transfer cheap good budget wins link,?_⟩
  intro h a ha
  obtain ⟨b,small,k,works⟩ := h ⟨a,ha⟩
  obtain ⟨j,cost⟩ := ha
  obtain ⟨m,large⟩ := escapes j
  refine ⟨b,small,max k m,?_⟩
  intro N hN
  exact works N (by omega) _ (cost _ (large N (by omega)))

/-- A length-specific success for every large n forces an eventual
winner, even if the presented examples each succeed at just one size. -/
theorem no_skipping_all (h : Transfer cheap good budget wins link)
    (feasible : ∃ a, Affordable cheap a)
    (hits : ∃ j, ∀ N ≥ j, ∃ u, cheap (link N) u ∧ good (link N) u) :
    ∃ b, budget b ∧ ∃ k, ∀ N ≥ k, wins b N := by
  obtain ⟨b,small,k,works⟩ := common_of_transfer cheap good budget wins link h feasible
  obtain ⟨j,fills⟩ := hits
  refine ⟨b,small,max k j,?_⟩
  intro N hN
  obtain ⟨u,hu,su⟩ := fills N (by omega)
  exact works N (by omega) u hu su

/-- A genuine boundary of the converse. A constant link can revisit the
same over-budget exception forever. The affordable local choice never wins.
The counterexample does not apply to the positive length exponents in 187. -/
theorem constant_link_boundary :
    let cheap : ∀ _ : Nat, Bool → Prop := fun _ a => a = false
    let good : ∀ _ : Nat, Bool → Prop := fun _ a => a = true
    let budget : Unit → Prop := fun _ => True
    let wins : Unit → Nat → Prop := fun _ _ => False
    let link : Nat → Nat := fun _ => 0
    (∃ a, Affordable cheap a) ∧ Common cheap good budget wins link ∧
      ¬ Transfer cheap good budget wins link := by
  intro cheap good budget wins link
  let a : Nat → Bool := fun n => decide (n = 0)
  have ok : Affordable cheap a := by
    refine ⟨1,fun n hn => ?_⟩
    simp [cheap,a,show n ≠ 0 by omega]
  refine ⟨⟨a,ok⟩,⟨(),trivial,0,?_⟩,?_⟩
  · intro N _ u hu su
    change u = false at hu
    change u = true at su
    cases hu.symm.trans su
  · intro h
    obtain ⟨_,_,k,works⟩ := h a ok
    exact works k (Nat.le_refl _) rfl

#print axioms select
#print axioms common_of_transfer
#print axioms characterization
#print axioms no_skipping_all
#print axioms constant_link_boundary

end Selection
