import Retract
import Size
import LK

/- Keep precisely the occurrences whose ordered literal triples belong to
the smaller presentation. Membership is by content, not clause identifier. -/
namespace Trim173.Filtered
open ProofSystems DepthHierarchy DepthHierarchy.LK

variable {A B : ThreeCNF} {a : B.Var → ℕ} {F : CNF ℕ}

noncomputable def select (r : Retract A B) (a : B.Var → ℕ) (F : CNF ℕ) : CNF ℕ := by
  classical
  exact F.filter fun C => decide (∃ c, (A.clause c).map
    (fun l => (a (r.incl.var l.1), l.2)) = C)

theorem sublist (r : Retract A B) (a : B.Var → ℕ) (F : CNF ℕ) :
    List.Sublist (select r a F) F := by
  unfold select
  exact List.filter_sublist

theorem renamed (r : Retract A B) (h : B.Renamed a F) :
    A.Renamed (a ∘ r.incl.var) (select r a F) := by
  classical
  refine ⟨h.injective.comp (Function.LeftInverse.injective r.var_id), ?_⟩
  intro C
  simp only [select, List.mem_filter, decide_eq_true_eq, Function.comp_apply]
  refine and_iff_right_of_imp ?_
  rintro ⟨c, rfl⟩
  apply (h.mem_iff _).mpr
  refine ⟨r.incl.clause c, ?_⟩
  simp only [ThreeCNF.clause, List.map_cons, List.map_nil, r.incl.lit]

theorem size_le (r : Retract A B) (h : B.Renamed a F) :
    (select r a F).size ≤ F.size := by
  rw [lengths (renamed r h), lengths h]
  exact Nat.mul_le_mul_right 3 (sublist r a F).length_le

/-- Each presentation of the original separating formula contains the
printed family, with no increase in size or change of retained names. -/
theorem interval (d k n : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k)
    {name : (separating d k n).Var → ℕ} (h : (separating d k n).Renamed name F) :
    n^(d+1) ≤ (select (Retract.actual d k n) name F).size ∧
      (select (Retract.actual d k n) name F).size ≤ F.size :=
  ⟨paper_lower d k n hn hk (renamed _ h), size_le _ h⟩

theorem original_lower (d k n : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k)
    {name : (separating d k n).Var → ℕ} (h : (separating d k n).Renamed name F) :
    n^(d+1) ≤ F.size := by
  obtain ⟨lo, hi⟩ := interval d k n hn hk h
  exact lo.trans hi

/-- With the indices chosen in Main.lean for Theorem 1.1, filtering
retains both proof bounds and satisfies the original input budget N. -/
theorem depth (d n N c : ℕ) (δ : ℝ)
    {name : (separating (d-1) n n).Var → ℕ}
    (h : (separating (d-1) n n).Renamed name F) (bound : F.size ≤ N)
    (easy : ∃ L, Refutation (Depth d) F L ∧ LK.size L ≤ N ^ c)
    (hard : ∀ L, Refutation (Depth (d - 1)) F L →
      (2 : ℝ) ^ (N : ℝ) ^ (δ / d) ≤ LK.size L) :
    let r := Retract.actual (d-1) n n
    let G := select r name F
    List.Sublist G F ∧ (paper (d-1) n n).Renamed (name ∘ r.incl.var) G ∧
      G.WidthAtMost 3 ∧ G.size ≤ N ∧
      (∃ L, Refutation (Depth d) G L ∧ LK.size L ≤ N ^ c) ∧
      (∀ L, Refutation (Depth (d - 1)) G L →
        (2 : ℝ) ^ (N : ℝ) ^ (δ / d) ≤ LK.size L) := by
  let r := Retract.actual (d-1) n n
  have target := renamed r h
  exact ⟨sublist r name F, target, Sequents.depth_separation (separating_both _ _ _)
    h target d N c δ ((size_le r h).trans bound) easy hard⟩

#print axioms sublist
#print axioms renamed
#print axioms size_le
#print axioms interval
#print axioms original_lower
#print axioms depth
end Trim173.Filtered
