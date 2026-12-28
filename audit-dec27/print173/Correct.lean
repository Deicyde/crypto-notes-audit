import Core

/-! The filter tests only the tag and the positions of the inner-table
coordinates. It is applied before indices are assigned. -/
namespace Print173
open DepthHierarchy DepthHierarchy.Listing DepthHierarchy.Lift

variable {A : ThreeCNF} {L : Listing ℕ} {q K : ℕ}

theorem keepWord_iff (name : A.Var → ℕ) (label : A.Clause → ℕ) (v : Var A q K) :
    keepWord q (varName name label v) = true ↔ Trim173.keep v := by
  cases v with
  | color T r w =>
    cases T with
    | root | ofVar | ofClause => exact iff_true_intro rfl
    | inner ch i =>
      change (!((i.val == 0) || (i.val == q))) = true ↔ 0 < i.val ∧ i.val < q
      have arith (t : ℕ) (ht : t ≤ q) :
          (!((t == 0) || (t == q))) = true ↔ 0 < t ∧ t < q := by
        simp
        omega
      exact arith i.val (Nat.le_of_lt_succ i.isLt)
  | value | carried | matched | aux => exact iff_true_intro rfl

/-- Restrict the name map, retaining the original clause labels.
The two constructor checks follow the pinned proof of Numbers.lifted. -/
theorem step_lists {name : A.Var → ℕ} {label : A.Clause → ℕ}
    (h : L.Lists A name label) (q M : ℕ) :
    Lists ((liftedVars q (rows q M) L).filter (keepWord q), liftedClauses q (rows q M) L)
      (Trim173.trimmed q M A) (fun v => varName name label v.val) (clauseName name label) := by
  have inj : Function.Injective (varName (τ := A) (q := q) (K := rows q M) name label) := by
    rintro ⟨⟩ ⟨⟩ <;> simp +contextual [varName, h.name_injective.eq_iff, h.label_injective.eq_iff,
      Fin.val_inj, toNat_inj, h.chainName_inj, h.tableName_inj]
  have labels : Function.Injective (clauseName (τ := A) (q := q) (K := rows q M) name label) := by
    rintro ⟨⟩ ⟨⟩ <;> simp +contextual [clauseName, h.label_injective.eq_iff,
      Fin.val_inj, toNat_inj, position_inj, h.chainName_inj]
  refine ⟨fun _ _ eq => Subtype.ext (inj eq), labels, ?_, h.mem_liftedClauses⟩
  · intro x
    change x ∈ (liftedVars q (rows q M) L).filter (keepWord q) ↔ _
    rw [List.mem_filter, h.mem_liftedVars]
    constructor
    · rintro ⟨⟨v, rfl⟩, ok⟩
      exact ⟨⟨v, (keepWord_iff name label v).mp ok⟩, rfl⟩
    · rintro ⟨⟨v, hv⟩, rfl⟩
      exact ⟨⟨v, rfl⟩, (keepWord_iff name label v).mpr hv⟩

theorem step_numbers (h : L.Numbers A) (q M : ℕ) :
    (step q (rows q M) L).Numbers (Trim173.trimmed q M A) := by
  obtain ⟨name, label, good⟩ := h.lists
  exact (step_lists good q M).renumber

theorem build_numbers (d k n : ℕ) :
    (build d k n).Numbers
      (Trim173.trimmedTimes (shares k n) (2^14 * (k * (8*n))) (OP (shares k n)) d) := by
  induction d with
  | zero => exact (ordering_lists _).renumber
  | succ d ih =>
    rw [build_succ]
    exact step_numbers ih (shares k n) (2^14 * (k * (8*n)))

theorem output_numbers (d k n : ℕ) :
    (output d k n).Numbers (Trim173.paper d k n) :=
  step_numbers (build_numbers d k n) k (2^14 * k)

#print axioms keepWord_iff
#print axioms step_lists
#print axioms step_numbers
#print axioms build_numbers
#print axioms output_numbers
end Print173
