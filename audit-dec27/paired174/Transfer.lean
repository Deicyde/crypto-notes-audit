import Pair
import InputCost
import DenseCNF.Statements
import Shared.LinearAlgebra.GrowthTactic

/-!
# The two outputs required by Theorem 11.7

The branch conditions are taken from DenseCNF.ProofSearch. Above a fixed
threshold, a satisfiable 3-CNF and an unsatisfiable 3-CNF cannot have the
same output. This conclusion needs no assumption about running time.

The last lemma applies the sequential input bound to any such distinct
outputs. It does not change the bit clock in the upstream theorem.
-/

namespace Audit174.Transfer
open ProofSystems Complexity DenseCNF

/-- This is exactly the part of ProofSearch following the time requirement. -/
def Branches (reduce : CNF ℕ → CNF ℕ) (C : ℝ) : Prop :=
  ∀ F : CNF ℕ, F.WidthAtMost 3 →
    let Φ := reduce F
    let N : ℝ := Φ.size
    F.size ≤ N ∧ ¬Φ.Satisfiable ∧
      (F.Satisfiable → HasResolutionRefutation Φ (C * N)) ∧
      (¬F.Satisfiable → NeedsSize Φ.toLinear (2 ^ N ^ (1 / 100 : ℝ)))

theorem proofSearch_iff : DenseCNF.ProofSearch ↔
    ∃ (reduce : CNF ℕ → CNF ℕ) (C : ℝ), PolyTime reduce ∧ Branches reduce C :=
  Iff.rfl

/-- The standalone example uses the same Boolean semantics as the paper's Lean files. -/
theorem pair_semantics : CNF.Satisfiable (V := ℕ) Pair.S ∧
    ¬ CNF.Satisfiable (V := ℕ) Pair.U :=
  ⟨Pair.sat, Pair.unsat⟩

theorem proper_width {F : CNF ℕ} (h : Pair.Proper F) : F.WidthAtMost 3 :=
  fun C hC => (h.2.2.2.1 C hC).1.le

theorem pair_width : CNF.WidthAtMost (V := ℕ) Pair.S 3 ∧ CNF.WidthAtMost (V := ℕ) Pair.U 3 :=
  ⟨proper_width Pair.proper_S, proper_width Pair.proper_U⟩

/-- The bit cost of an upstream formula is additive, with one list terminator,
two extra bits per clause and one extra bit per literal. -/
theorem formula_bits (F : CNF ℕ) :
    codeLength F = Pair.bits (fun l => codeLength l + 1) (fun _ => 2) 1 F := by
  have clause (A : Clause ℕ) :
      codeLength A = 1 + (A.map (fun l => codeLength l + 1)).sum := by
    induction A with
    | nil => rfl
    | cons l A ih =>
      rw [DenseCNF.Search.codeLength_cons, List.map_cons, List.sum_cons, ih]
      omega
  unfold Pair.bits
  induction F with
  | nil => rfl
  | cons A F ih =>
    rw [DenseCNF.Search.codeLength_cons, clause A, ih, List.map_cons, List.sum_cons,
      List.flatten_cons, List.map_append, List.sum_append]
    have rearrange (u v z : ℕ) : (1 + u) + (1 + v + z) + 1 = 1 + (2 + v) + (u + z) := by omega
    exact rearrange (A.map (fun l => codeLength l + 1)).sum
      (F.map (fun _ => 2)).sum (F.flatten.map (fun l => codeLength l + 1)).sum

theorem pair_bits : codeLength Pair.U = codeLength Pair.S := by
  rw [formula_bits Pair.U, formula_bits Pair.S]
  exact Pair.equal_bits _ _ _

/-- No positivity premise on C is necessary. The quadratic comparison is the
same growth estimate used for the time budget in ProofSearch.Consequences. -/
theorem threshold (C : ℝ) :
    ∃ K : ℕ, ∀ N ≥ K, C * (N : ℝ) < (2 : ℝ) ^ (N : ℝ) ^ (1 / 100 : ℝ) := by
  have grows (d : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((N + 1) ^ d : ℕ) < (2 : ℝ) ^ (N : ℝ) ^ (1 / 100 : ℝ) := by growth
  obtain ⟨N₀, large⟩ := grows 2
  refine ⟨max ⌈C⌉₊ N₀, fun N hN => ?_⟩
  have ceil_le : ⌈C⌉₊ ≤ N := (le_max_left _ _).trans hN
  have cn : C ≤ (N : ℝ) := (Nat.le_ceil C).trans (Nat.cast_le.mpr ceil_le)
  have nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  refine lt_of_le_of_lt ?_ (large N ((le_max_right _ _).trans hN))
  refine (mul_le_mul_of_nonneg_right cn nn).trans ?_
  push_cast
  nlinarith

variable {reduce : CNF ℕ → CNF ℕ} {C : ℝ} {F G : CNF ℕ}

/-- The output for F has a short ordinary refutation. If it were also the
output for G, conversion without additional lines would violate the lower
bound. Only F needs to be large, since its output cannot be shorter. -/
theorem distinct_of_gap {K : ℕ} (spec : Branches reduce C)
    (gap : ∀ N ≥ K, C * (N : ℝ) < (2 : ℝ) ^ (N : ℝ) ^ (1 / 100 : ℝ))
    (wf : F.WidthAtMost 3) (wg : G.WidthAtMost 3)
    (sat : F.Satisfiable) (unsat : ¬ G.Satisfiable) (large : K ≤ F.size) :
    reduce F ≠ reduce G := by
  intro eq
  obtain ⟨longer, _, easy, _⟩ := spec F wf
  obtain ⟨_, _, _, hard⟩ := spec G wg
  obtain ⟨R, r, short⟩ := easy sat
  obtain ⟨T, t, same⟩ := r.toLinear
  have lower := hard unsat
  rw [← eq] at lower
  have bound := lower T t
  rw [same] at bound
  have big : K ≤ (reduce F).size := large.trans (Nat.cast_le.mp longer)
  exact (gap _ big).not_ge (bound.trans short)

theorem separates (h : Branches reduce C) :
    ∃ K : ℕ, ∀ F G : CNF ℕ, F.WidthAtMost 3 → G.WidthAtMost 3 →
      F.Satisfiable → ¬ G.Satisfiable → K ≤ F.size → reduce F ≠ reduce G := by
  obtain ⟨K, gap⟩ := threshold C
  exact ⟨K, fun _ _ wf wg sat unsat large => distinct_of_gap h gap wf wg sat unsat large⟩

/-- The two deadlines may differ. Both runs have to visit the cell immediately
after the common prefix. The two outputs here are formulas, not refutations. -/
theorem read_both {M : TuringMachine} {p a b : List Bool} {t u : ℕ}
    (diff : reduce F ≠ reduce G)
    (left : encode F = p ++ a) (right : encode G = p ++ b)
    (f : M.Outputs (encode F) (encode (reduce F)) t)
    (g : M.Outputs (encode G) (encode (reduce G)) u) :
    p.length < t ∧ p.length < u ∧
      (∃ i < t, (M.run (encode F) i).inputHead = p.length + 1) ∧
      (∃ j < u, (M.run (encode G) j).inputHead = p.length + 1) := by
  have ne : encode (reduce F) ≠ encode (reduce G) := fun eq => diff (encode_injective eq)
  rw [left] at f
  rw [right] at g
  obtain ⟨lt, hit⟩ := DenseCNF.Search.ReadCost.must_visit f g ne
  obtain ⟨lt', hit'⟩ := DenseCNF.Search.ReadCost.must_visit g f (Ne.symm ne)
  rw [left, right]
  exact ⟨lt, lt', hit, hit'⟩

#print axioms proofSearch_iff
#print axioms pair_semantics
#print axioms pair_width
#print axioms formula_bits
#print axioms pair_bits
#print axioms threshold
#print axioms distinct_of_gap
#print axioms separates
#print axioms read_both

end Audit174.Transfer
