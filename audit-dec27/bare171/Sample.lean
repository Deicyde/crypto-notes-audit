import SampleData

/-! Finite sample bridge with a list count of common variables. -/
namespace Bare171
open ProofSystems ProofSystems.Frege ProofSystems.RandomCNF RandomFrege

variable {n k m q : Nat} {Φ : CNF Nat}

def WidthList (Φ : CNF Nat) (k : Nat) :=
  ∀ C ∈ Φ, (supp C).length = k ∧ (supp C).Nodup

def OverlapList (Φ : CNF Nat) (q : Nat) :=
  ∀ C ∈ Φ, ∀ D ∈ Φ, C ≠ D → ((supp C).filter (fun v => decide (v ∈ supp D))).length ≤ q

theorem separated (width : WidthList Φ k) (overlap : OverlapList Φ q)
    (many : 3 ≤ k) (small : q+2 ≤ k) : Separated Φ := by
  constructor
  · intro C hc a b sub
    have size := (width C hc).2.length_le_of_subset sub
    rw [(width C hc).1] at size
    change k ≤ 2 at size
    omega
  · intro C hc D hd v sub
    apply Classical.byContradiction
    intro ne
    have h := overlap C hc D hd ne
    have subset : supp C ⊆ v :: (supp C).filter (fun i => decide (i ∈ supp D)) := by
      intro i hi
      rcases List.mem_cons.mp (sub hi) with eq | m
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hi,decide_eq_true m⟩))
    have bound := (width C hc).2.length_le_of_subset subset
    rw [(width C hc).1,List.length_cons] at bound
    omega

theorem sample_width (ω : Sample n k m) : WidthList (overNat ω.toCNF) k := by
  intro C hc
  obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hc
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  simp only [supp,List.map_ofFn,List.length_ofFn,true_and]
  apply List.pairwise_iff_getElem.mpr
  intro u v hu hv lt
  rw [List.getElem_ofFn,List.getElem_ofFn]
  intro eq
  have same := (ω j).2 (a₁ := ⟨u, by simpa using hu⟩) (a₂ := ⟨v, by simpa using hv⟩) (Fin.ext eq)
  exact (Nat.ne_of_lt lt) (congrArg Fin.val same)

theorem lift_unsat {Γ : CNF (Fin n)} (no : ¬ Γ.Satisfiable) : ¬(overNat Γ).Satisfiable := by
  rintro ⟨x,hx⟩
  apply no
  refine ⟨fun i => x i.val,fun C hc => ?_⟩
  obtain ⟨_,mem,e⟩ := hx _ (List.mem_map_of_mem hc)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
  exact ⟨l,hl,e⟩

theorem sample_exact (basis : List Connective) (ω : Sample n k m)
    (unsat : ¬ ω.toCNF.Satisfiable) (many : 3 ≤ k) (small : q+2 ≤ k)
    (overlap : OverlapList (overNat ω.toCNF) q) :
    (¬ ∃ lines, RefutesInDepth (shoenfield basis) 1 (overNat ω.toCNF) lines) ∧
    (∃ lines, RefutesInDepth (shoenfield basis) 2 (overNat ω.toCNF) lines) := by
  constructor
  · rintro ⟨lines,h,d⟩
    exact no_depth_one (separated (sample_width ω) overlap many small) basis lines h d
  · refine depth_two basis n ?_ (lift_unsat unsat)
    intro C hc l hl
    obtain ⟨A,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
    exact a.1.isLt

/-- The complete full-basis example selected by the upstream tests. -/
theorem actual_system :
    (shoenfield [.const false,.const true,.not,.and,.or,.imp]).Complete
      [.const false,.const true,.not,.and,.or,.imp] :=
  shoenfield_complete (by decide) (by decide)

#print axioms separated
#print axioms sample_width
#print axioms lift_unsat
#print axioms sample_exact
#print axioms actual_system
end Bare171
