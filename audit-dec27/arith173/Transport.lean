import TrimArith

/-! Transport the native false-clause search reduction. The shape and
number of leaves of each tree are unchanged, even if distinct variable
names are identified. No uniformity assumptions on the maps are needed. -/
namespace ArithCheck173
open Complexity DepthHierarchy DepthHierarchy.Arithmetic

section Trees
variable {V W X Y : Type} (ask : V → W) (answer : X → Y)

def relabel : DecisionTree V X → DecisionTree W Y
  | .leaf b => .leaf (answer b)
  | .query i next => .query (ask i) (fun b => relabel (next b))

theorem relabel_eval (T : DecisionTree V X) (ξ : W → Bool) :
    (relabel ask answer T).eval ξ = answer (T.eval (ξ ∘ ask)) := by
  induction T with
  | leaf => rfl
  | query i next ih => exact ih (ξ (ask i))

theorem relabel_depth (T : DecisionTree V X) :
    (relabel ask answer T).depth = T.depth := by
  induction T with
  | leaf => rfl
  | query i next ih => simp only [relabel, DecisionTree.depth, ih]

theorem relabel_size (T : DecisionTree V X) :
    (relabel ask answer T).size = T.size := by
  induction T with
  | leaf => rfl
  | query i next ih => simp only [relabel, DecisionTree.size, ih]
end Trees

variable {A B : ThreeCNF} {Q : Arithmetic.Formula 2} {k : ℕ}

theorem false_clause (f : Trim173.Hom A B) (ξ : B.Var → Bool) (c : A.Clause) :
    B.Falsifies ξ (f.clause c) ↔ A.Falsifies (ξ ∘ f.var) c := by
  simp only [ThreeCNF.Falsifies, f.lit, Function.comp_apply]

/-- Precompose the assignment with the variable map. The input and
oracle answers are unchanged, and the final clause is sent forward. -/
def transport (f : Trim173.Hom A B) (R : SearchReduction A Q k) : SearchReduction B Q k where
  input := relabel f.var id R.input
  oracle v := relabel f.var id (R.oracle v)
  solution y := relabel f.var f.clause (R.solution y)
  input_short ξ := by
    rw [relabel_eval]
    exact R.input_short (ξ ∘ f.var)
  input_shallow := by rw [relabel_depth]; exact R.input_shallow
  oracle_shallow v := by rw [relabel_depth]; exact R.oracle_shallow v
  solution_shallow y := by rw [relabel_depth]; exact R.solution_shallow y
  correct ξ y h := by
    simp only [relabel_eval] at h
    rw [relabel_eval, false_clause]
    exact R.correct (ξ ∘ f.var) y h

variable {η : Provable.Family} {a : ℕ}

/-- A reading only has to interpret the clauses that the arithmetic
family actually supplies. Its domain and hypotheses stay unchanged. -/
def reading (f : Trim173.Hom A B) (R : Provable.Reading η a A) :
    Provable.Reading η a B where
  var := f.var ∘ R.var
  clause := f.clause ∘ R.clause
  reads C h j := by
    rw [Function.comp_apply, f.lit, ← R.reads C h j]
    rfl

abbrev trimmedEta (d a : ℕ) := Trim173.trimmedTimes a a (OP a) d

theorem both (d a : ℕ) : Trim173.Both (eta d a) (trimmedEta d a) :=
  Trim173.repeated a a (OP a) d

theorem reductions (d a : ℕ) (Q : Arithmetic.Formula 2) (k : ℕ) :
    Nonempty (SearchReduction (eta d a) Q k) ↔
      Nonempty (SearchReduction (trimmedEta d a) Q k) := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := both d a
  exact ⟨Nonempty.map (transport f), Nonempty.map (transport g)⟩

theorem readings (d a : ℕ) (η : Provable.Family) :
    Nonempty (Provable.Reading η a (eta d a)) ↔
      Nonempty (Provable.Reading η a (trimmedEta d a)) := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := both d a
  exact ⟨Nonempty.map (reading f), Nonempty.map (reading g)⟩

theorem reading_eta (d a : ℕ) [NeZero a] :
    Nonempty (Provable.Reading (Provable.etaFamily d) a (trimmedEta d a)) :=
  (readings d a _).mp (Provable.reading_eta a d)

/-- The same exponent works simultaneously for both families. -/
theorem shared_bound (d : ℕ) {Q : Arithmetic.Formula 2} (hQ : IsSigma 1 Q)
    (total : ProvesTotal (d+1) Q) :
    ∃ c : ℕ, ∀ a k : ℕ, (SearchReduction (eta d a) Q k → a ≤ (k+2)^c) ∧
      (SearchReduction (trimmedEta d a) Q k → a ≤ (k+2)^c) := by
  obtain ⟨c, hard⟩ := Arithmetic.no_short_reduction d hQ total
  refine ⟨c, fun a k => ⟨hard a k, fun R => ?_⟩⟩
  exact ((reductions d a Q k).mpr ⟨R⟩).elim (hard a k)

theorem no_short_reduction (d : ℕ) {Q : Arithmetic.Formula 2} (hQ : IsSigma 1 Q)
    (total : ProvesTotal (d+1) Q) :
    ∃ c : ℕ, ∀ a k : ℕ, SearchReduction (trimmedEta d a) Q k → a ≤ (k+2)^c := by
  obtain ⟨c, hard⟩ := shared_bound d hQ total
  exact ⟨c, fun a k => (hard a k).2⟩

#print axioms relabel_eval
#print axioms relabel_depth
#print axioms relabel_size
#print axioms false_clause
#print axioms transport
#print axioms reading
#print axioms both
#print axioms reductions
#print axioms readings
#print axioms reading_eta
#print axioms shared_bound
#print axioms no_short_reduction
end ArithCheck173
