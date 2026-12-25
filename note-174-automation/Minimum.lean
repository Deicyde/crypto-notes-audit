import InputCost

/-!
# Exact proof budgets for the two four-clause inputs

Both contradictory unit lines are necessary, even in a parity proof.
Their order has no effect on the number of bits on the proof tape.
-/

namespace DenseCNF.Search.ReadCost
open Complexity ProofSystems

/-- A line which is the only input condition violated by some assignment
must occur in every refutation, regardless of the choice of inferences. -/
theorem needed {V : Type} {F R : List (LinearClause V)} {D : LinearClause V}
    (proof : ParityResolution.Refutation F R) (x : V → Bool)
    (only : ∀ A ∈ F, A ≠ D → A.Holds x) : D ∈ R := by
  by_contra absent
  apply LinearClause.not_holds_nil (x := x)
  refine proof.1.forall_mem_within (P := fun A => A.Holds x) ?_ _ proof.2
  intro ps A rule used _ previous
  cases rule with
  | clause ax => exact only A ax (fun eq => absent (eq ▸ used))
  | implied imp => exact imp x (previous _ (.head _)) (previous _ (.tail _ (.head _)))

theorem necessary_units {k v : ℕ} {R : List (LinearClause ℕ)}
    (proof : ParityResolution.Refutation (late k v).toLinear R) (b : Bool) :
    (unit v b).toLinear ∈ R := by
  refine needed proof (fun j => if j = v then !b else true) ?_
  intro A h ne
  have pos (j : ℕ) (avoid : (unit j true).toLinear ≠ (unit v b).toLinear) :
      (unit j true).toLinear.Holds (fun i => if i = v then !b else true) := by
    by_cases same : j = v
    · subst j
      cases b
      · simp [unit,Clause.Holds]
      · exact (avoid rfl).elim
    · simp [unit,Clause.Holds,same]
  simp only [late,CNF.toLinear,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact pos _ ne
  · exact pos _ ne
  · exact pos _ ne
  · cases b
    · exact (ne rfl).elim
    · simp [unit,Clause.Holds]

private theorem bits_perm {V : Type} [Coded V] {U W : List V} (h : U.Perm W) :
    codeLength U = codeLength W := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [codeLength_cons,ih]
  | swap => simp only [codeLength_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem lower {k v : ℕ} {R : List (LinearClause ℕ)}
    (proof : ParityResolution.Refutation (late k v).toLinear R) :
    3 ≤ R.length ∧ 4*v + 21 ≤ codeLength R := by
  have unique : (witness v).Nodup := by simp [witness,unit,Clause.toLinear]
  have subset : witness v ⊆ R := by
    intro A mem
    simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact proof.2
    · exact necessary_units proof true
    · exact necessary_units proof false
  obtain ⟨l,perm,sub⟩ := List.subperm_iff.mp (unique.subperm subset)
  have len : 3 ≤ l.length := sub.length_le
  have bits := codeLength_le_of_sublist sub
  rw [bits_perm perm,witness_bits,codeLength_eq v,size_enc_nat] at bits
  exact ⟨len.trans_eq perm.length_eq,by omega⟩

/-- The very same proof minimizes both resources. -/
theorem exact_minima (k v : ℕ) (hv : v = 0 ∨ v = 1) :
    Shortest (late k v) (4*v+21) ∧
      IsLeast {j : ℕ | ∃ R, ParityResolution.Refutation (late k v).toLinear R ∧ R.length = j} 3 := by
  obtain ⟨_,valid,len,bits⟩ := short_proofs k v hv
  refine ⟨⟨⟨_,valid,bits⟩,?_⟩,⟨⟨_,valid,len⟩,?_⟩⟩
  · rintro _ ⟨R,h,rfl⟩
    exact (lower h).2
  · rintro _ ⟨R,h,rfl⟩
    exact (lower h).1

#print axioms needed
#print axioms necessary_units
#print axioms lower
#print axioms exact_minima
end DenseCNF.Search.ReadCost
