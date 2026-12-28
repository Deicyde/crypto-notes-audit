import DepthHierarchy.Arithmetic.Standard
import DepthHierarchy.Arithmetic.Numbers
import Shared.Complexity.Boolean.DecisionTree

/- Note 173. It suffices to simulate the target predicate on short answers and
   on the oracle positions it can inspect there. Use the actual reduction type. -/
namespace DepthHierarchy.Arithmetic.Cutoff
open FirstOrder Language Complexity

def guard (t : Term 2) (Q : Formula 2) : Formula 2 :=
  ∼((.rel .le ![&1,t] : Formula 2) ⟹ ∼Q)

theorem guard_sigma {Q : Formula 2} (t : Term 2) (h : IsSigma 1 Q) : IsSigma 1 (guard t Q) :=
  .imp (.imp (.atomic (by constructor)) (.imp h .bot)) .bot

theorem guard_sat {M : Type} [Numbers M] {α : M → Prop} {v : Fin 2 → M}
    {t : Term 2} {Q : Formula 2} :
    Sat α (guard t Q) v ↔ v 1 ≤ eval v t ∧ Sat α Q v := by
  simp only [guard, sat_not, sat_imp, sat_le, not_imp, not_not]
  rfl

theorem guard_total {Q : Formula 2} {i : ℕ} {t : Term 2}
    (small : ∀ (M : Type) [Numbers M] (α : M → Prop), (letI := withOracle α; M ⊨ T₂ i) →
      ∀ b : M, ∃ y, y ≤ eval ![b,y] t ∧ Sat α Q ![b,y]) :
    ProvesTotal i (guard t Q) := by
  rintro @⟨M, s, model, _⟩ e v
  obtain ⟨_, α, rfl⟩ := exists_numbers (model_T₂_iff.1 model).1
  let := withOracle α
  rw [Subsingleton.elim e Empty.elim]
  change Sat α (∀' ∃' guard t Q) v
  intro b none
  obtain ⟨y, hy⟩ := small M α model b
  apply none y
  change Sat α (guard t Q) (Fin.snoc (Fin.snoc v b) y)
  have env : Fin.snoc (Fin.snoc v b) y = ![b,y] := by
    funext j
    fin_cases j <;> rfl
  rw [env, guard_sat]
  exact hy

abbrev Oracle := ℕ → Bool

def solves (P : Formula 2) (α : Oracle) (a y : ℕ) : Prop :=
  Holds (fun v => α v) P ![a,y]

/-- The bounds B and L are bit lengths. The unmodified machines need be shallow
    only on short queries and answers, and the target input may be adaptive. -/
theorem simulation {P Q : Formula 2} {t : Term 2} {a k B L : ℕ}
    (input : Oracle → ℕ) (ask : ℕ → Oracle → Bool) (back : ℕ → Oracle → ℕ)
    (input_short : ∀ α, (input α).size ≤ k)
    (input_tree : HasDecisionTree input k)
    (ask_tree : ∀ v : ℕ, v.size ≤ L → HasDecisionTree (ask v) k)
    (back_tree : ∀ y : ℕ, y.size ≤ B → HasDecisionTree (back y) k)
    (small : ∀ β b y, Nat.size b ≤ k → solves (guard t Q) β b y → y.size ≤ B)
    (localQ : ∀ β γ b y, Nat.size b ≤ k → Nat.size y ≤ B →
      (∀ v : ℕ, v.size ≤ L → β v = γ v) → solves Q β b y → solves Q γ b y)
    (correct : ∀ α y, solves Q (fun v => ask v α) (input α) y → solves P α a (back y α)) :
    Nonempty (Reduction P a (guard t Q) k) := by
  let ask' (v : ℕ) := if v.size ≤ L then ask v else fun _ => false
  let back' (y : ℕ) := if y.size ≤ B then back y else fun _ => 0
  refine ⟨⟨input, ask', back', input_short, input_tree, ?_, ?_, ?_⟩⟩
  · intro v
    dsimp [ask']
    split
    · exact ask_tree v ‹_›
    · exact .const _
  · intro y
    dsimp [back']
    split
    · exact back_tree y ‹_›
    · exact .const _
  · intro α y h
    have hy := small (fun v => ask' v α) _ _ (input_short α) h
    have hQ : solves Q (fun v => ask' v α) (input α) y :=
      holds_iff_sat.2 (guard_sat.mp (holds_iff_sat.1 h)).2
    change solves P α a (back' y α)
    rw [show back' y = back y from ite_eq_left hy]
    exact correct α y (localQ _ _ _ _ (input_short α) hy
      (fun v hv => by simp [ask',hv]) hQ)

#print axioms guard_sigma
#print axioms guard_sat
#print axioms guard_total
#print axioms simulation
end DepthHierarchy.Arithmetic.Cutoff
