import CircuitBounds.Seeded.Circuits
import CircuitBounds.Seeded

/-!
# Can proof lines use variables absent from the input formula?

The original input is reindexed along an arbitrary injection into a larger
type. Its clauses are unchanged apart from that renaming. The ambient type
of the proof now includes all the additional variables. No new axioms about
them are added.

The projection and the encoding results below are unconditional. The theorems
`frege` and `algebraic` take the upstream polymorphic lower bounds as hypotheses. This
file does not import or reprove either lower bound. The relevant expressions
are in note 172, relative to lean/CircuitBounds at a9d52cd52f439085d5bcb306a8c318cd258878e9.

* Seeded.lean, lines 14–15 and 93–99 define IsEncoding and give the two encodings.
* Main.lean, lines 45–48 state frege_lower_bound_of_encoding.
* Algebraic.lean, lines 126–128 state algebraic_lower_bound_of_encoding.
* Definitions.lean, lines 100–115 define the proof-size predicates.
-/

namespace Audit172.Fresh
open CircuitBounds ProofSystems

variable {V W : Type} {n s : ℕ}

/-- Reindex a formula without adding literals or clauses. -/
def reindex (e : V ↪ W) (Φ : CNF V) : CNF W :=
  Φ.map (List.map (fun l => (e l.1, l.2)))

/-- Extra variables are false under the projection. On the image of the
embedding the projection recovers the original variable, also if V is empty. -/
theorem projection (e : V ↪ W) (Φ : CNF V) :
    (Constraints.ofCNF (reindex e Φ)).ReducesTo (Constraints.ofCNF Φ) := by
  classical
  let ρ : Projection W V := fun w =>
    if h : ∃ v, e v = w then Atom.lit h.choose true else Atom.const false
  have recover (v : V) : ρ (e v) = Atom.lit v true := by
    have h : ∃ u, e u = e v := ⟨v, rfl⟩
    dsimp only [ρ]
    rw [dite_eq_left h, e.injective h.choose_spec]
  have values (x : V → Bool) (v : V) : ρ.values x (e v) = x v := by
    change (ρ (e v)).eval x = x v
    rw [recover, Atom.eval_lit]
    cases x v <;> rfl
  refine ⟨ρ, ?_⟩
  rintro _ ⟨A, ha, rfl⟩
  unfold reindex at ha
  obtain ⟨B, hb, rfl⟩ := List.mem_map.mp ha
  refine Or.inr ⟨Clause.Holds B, ⟨B, hb, rfl⟩, ?_⟩
  rintro x ⟨⟨v, b⟩, mem, truth⟩
  exact ⟨(e v, b), List.mem_map.mpr ⟨(v, b), mem, rfl⟩, (values x v).trans truth⟩

/-- Composing with the upstream reduction preserves the exact hypothesis
of the polymorphic lower bounds. No translation of the proof is needed. -/
theorem encoding {Φ : CNF V} {f : Input n → Bool}
    (e : V ↪ W) (h : IsEncoding Φ s f) : IsEncoding (reindex e Φ) s f := by
  intro U fits
  obtain ⟨_, first⟩ := projection e Φ
  obtain ⟨_, second⟩ := h U fits
  exact ⟨_, Projection.Reduces.trans first second⟩

theorem circuit_encoding (f : Input n → Bool) (e : Var n s ↪ W) :
    IsEncoding (reindex e (circuitFormula s f)) s f :=
  encoding e (circuitFormula_isEncoding s f)

theorem split_encoding (f : Input n → Bool) (e : (Var n s ⊕ Fin s × Fin 2 × ℕ) ↪ W) :
    IsEncoding (reindex e (splitFormula s f)) s f :=
  encoding e (splitFormula_isEncoding s f)

/-- A concrete extension with an arbitrary disjoint collection of new names. -/
def addNames (V W : Type) : V ↪ (V ⊕ W) :=
  ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

theorem fresh_names (f : Input n → Bool) (s : ℕ) (W : Type) :
    IsEncoding (reindex (addNames _ W) (circuitFormula s f)) s f :=
  circuit_encoding f _

/-- The right-hand side of frege_lower_bound_of_encoding, with F fixed. -/
def FregeInput (F : Frege.System) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d n s : ℕ, 0 < d → 0 < n → (C * n) ^ (25 * d) ≤ s → s ≤ 2 ^ n →
    ∀ (f : Input n → Bool) {V : Type} [DecidableEq V] {Φ : CNF V}, IsEncoding Φ s f →
      NeedsFregeSize F d Φ (2 ^ ((s : ℝ) ^ (1 / (25 * d) : ℝ) / C))

/-- The right-hand side of algebraic_lower_bound_of_encoding. -/
def AlgebraicInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, 4 ≤ n → C * n * Λ n ≤ s →
    ∀ (f : Input n → Bool) {V : Type} [DecidableEq V] {Φ : CNF V}, IsEncoding Φ s f →
      NeedsAlgebraicSize Φ (2 ^ (s / (C * Λ s)))

/-- The same C works for all target variable types and injections. Frege
refutations here may use any variables in W, including outside the image. -/
theorem frege (F : Frege.System) (bound : FregeInput F) :
    ∃ C : ℝ, 0 < C ∧ ∀ d n s : ℕ, 0 < d → 0 < n → (C * n) ^ (25 * d) ≤ s → s ≤ 2 ^ n →
      ∀ (f : Input n → Bool) {W : Type} [DecidableEq W] (e : Var n s ↪ W),
        NeedsFregeSize F d (reindex e (circuitFormula s f))
          (2 ^ ((s : ℝ) ^ (1 / (25 * d) : ℝ) / C)) := by
  obtain ⟨C, pos, hard⟩ := bound
  exact ⟨C, pos, fun d n s hd hn large small f W _ e =>
    hard d n s hd hn large small f (circuit_encoding f e)⟩

/-- Simultaneously covers SOS, PCR over every field, and resolution with
the original size measures and with the same constant for all extensions. -/
theorem algebraic (bound : AlgebraicInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, 4 ≤ n → C * n * Λ n ≤ s →
      ∀ (f : Input n → Bool) {W : Type} [DecidableEq W] (e : Var n s ↪ W),
        NeedsAlgebraicSize (reindex e (circuitFormula s f)) (2 ^ (s / (C * Λ s))) := by
  obtain ⟨C, pos, hard⟩ := bound
  exact ⟨C, pos, fun n s hn large f W _ e => hard n s hn large f (circuit_encoding f e)⟩

#print axioms projection
#print axioms encoding
#print axioms circuit_encoding
#print axioms split_encoding
#print axioms fresh_names
#print axioms frege
#print axioms algebraic


/-- The missing direction of the lifting result cannot show up on a
target for which the final formula itself is unsatisfiable. A different
reduction, from the final formula to every circuit that fits, rules it out. -/
theorem protects {Φ : CNF V} {f : Input n → Bool}
    (enc : IsEncoding Φ s f) (no : ¬ Φ.Satisfiable) (U : SeededCircuit n) (fits : U.size ≤ s) :
    ¬ ∃ y : U.Var → Bool, ∀ Γ ∈ U.tau f, Γ y := by
  obtain ⟨p,r⟩ := enc U fits
  rintro ⟨y,ok⟩
  apply no
  refine ⟨p.values y, fun D mem => ?_⟩
  rcases r (Clause.Holds D) ⟨D,mem,rfl⟩ with always | ⟨Γ,member,imp⟩
  · exact always y
  · exact imp y (ok Γ member)

theorem all_replacements {f : Input n → Bool} (no : ¬ (circuitFormula s f).Satisfiable)
    (U : SeededCircuit n) (fits : U.size ≤ s) :
    ¬ ∃ y : U.Var → Bool, ∀ Γ ∈ U.tau f, Γ y :=
  protects (circuitFormula_isEncoding s f) no U fits

theorem split_replacements {f : Input n → Bool} (no : ¬ (splitFormula s f).Satisfiable)
    (U : SeededCircuit n) (fits : U.size ≤ s) :
    ¬ ∃ y : U.Var → Bool, ∀ Γ ∈ U.tau f, Γ y :=
  protects (splitFormula_isEncoding s f) no U fits

#print axioms protects
#print axioms all_replacements
#print axioms split_replacements

end Audit172.Fresh
