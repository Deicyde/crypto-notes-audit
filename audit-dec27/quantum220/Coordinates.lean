
/- Independent checks for Theorem 1.1 and Corollary 1.2. -/
noncomputable section
namespace QuantumEntropy.Coordinates
open Shared.Quantum Finset
open scoped ComplexOrder
variable {α : Type}
section
variable [Fintype α] [DecidableEq α]

theorem positive_dim (ρ : State α) (a : α) : 0 < ρ.dim a := by
  by_contra h
  have : IsEmpty (∀ i, Fin (ρ.dim i)) := ⟨fun x => h ((Nat.zero_le _).trans_lt (x a).isLt)⟩
  simpa [Matrix.trace] using ρ.isDensity.trace_eq_one

theorem marginal_trace (ρ : State α) (X : Finset α) : (marginal ρ.matrix X).trace = 1 := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun a => Fin (ρ.dim a)
  have h := (e.symm.sum_comp (fun z => ρ.matrix z z)).trans ρ.isDensity.trace_eq_one
  rw [Fintype.sum_prod_type] at h
  exact h

/-- Empty marginal computed by the exact partial trace, without using strong subadditivity. -/
theorem empty_marginal (ρ : State α) : marginal ρ.matrix ∅ = 1 := by
  have same (x y : ∀ a : {a // a ∈ (∅ : Finset α)}, Fin (ρ.dim a)) : x = y := by
    funext a
    exact False.elim ((Finset.notMem_empty _) a.property)
  apply Matrix.ext
  intro x y
  rw [same y x, Matrix.one_apply_eq]
  have h := marginal_trace ρ ∅
  rw [Matrix.trace, Finset.sum_eq_single_of_mem x (mem_univ _)
    (fun i _ ne => False.elim (ne (same i x)))] at h
  exact h

theorem empty_entropy (ρ : State α) : ρ.entropy ∅ = 0 := by
  rw [State.entropy, empty_marginal, vonNeumannEntropy, cfc_apply_one]
  simp

end

def ExplicitStates : Prop :=
  ∀ d : System → ℕ, (∀ a, 0 < d a) → ∀ M : Op (∀ a, Fin (d a)), M.PosSemidef → M.trace = 1 →
    0 ≤ penalizedZY (10 ^ 5) (fun X => vonNeumannEntropy (marginal M X))

theorem state_scope : InequalityHolds ↔ ExplicitStates := by
  constructor
  · intro h d _ M pos tr
    exact h ⟨d, M, pos, tr⟩
  · intro h ρ
    exact h ρ.dim (positive_dim ρ) ρ.matrix ρ.isDensity.posSemidef ρ.isDensity.trace_eq_one

abbrev Vector (β : Type) := {X : Finset β // X.Nonempty} → ℝ

def project (S : Finset α → ℝ) : Vector α := fun X => S X.1

def restore (t : Vector α) (X : Finset α) : ℝ :=
  if h : X.Nonempty then t ⟨X, h⟩ else 0

theorem project_restore (t : Vector α) : project (restore t) = t := by
  funext X
  simp [project, restore, X.property]

theorem restore_project {S : Finset α → ℝ} (h : S ∅ = 0) : restore (project S) = S := by
  funext X
  rcases X.eq_empty_or_nonempty with rfl | hx
  · simp [restore, h]
  · simp [restore, project, hx]

theorem project_continuous : Continuous (@project α) :=
  continuous_pi fun X => continuous_apply X.val

theorem restore_continuous : Continuous (@restore α) := by
  apply continuous_pi
  intro X
  by_cases h : X.Nonempty
  · simpa only [restore, dite_eq_left h] using (continuous_apply (A := fun _ : {X : Finset α // X.Nonempty} => ℝ) ⟨X, h⟩)
  · simp only [restore, dite_eq_right h]
    exact continuous_const

/-- The separating table also works when stored only on nonempty subsets. -/
theorem independent_scope : InequalityIsIndependent ↔
    ∃ t : Vector System, Basic (restore t) ∧ ∀ C, penalizedZY C (restore t) = -1 := by
  constructor
  · rintro ⟨S, hs, sep⟩
    exact ⟨project S, by rw [restore_project hs.empty]; exact hs,
      by rw [restore_project hs.empty]; exact sep⟩
  · rintro ⟨t, h, sep⟩
    exact ⟨restore t, h, sep⟩

def paperQuantum (n : ℕ) : Set (Vector (Fin n)) :=
  closure (Set.range (fun ρ : State (Fin n) => project ρ.entropy))

def paperBasic (n : ℕ) : Set (Vector (Fin n)) := {t | Basic (restore t)}

theorem quantum_iff {n : ℕ} {S : Finset (Fin n) → ℝ} :
    S ∈ quantumCone n ↔ S ∅ = 0 ∧ project S ∈ paperQuantum n := by
  constructor
  · intro h
    refine ⟨?_, map_mem_closure project_continuous h ?_⟩
    · exact (Set.EqOn.closure (f := (· ∅)) (Set.forall_mem_range.2 empty_entropy)
        (continuous_apply _) continuous_const) h
    · rintro _ ⟨ρ, rfl⟩
      exact ⟨ρ, rfl⟩
  · rintro ⟨hz, ht⟩
    rw [← restore_project hz]
    refine map_mem_closure restore_continuous ht ?_
    rintro _ ⟨ρ, rfl⟩
    exact ⟨ρ, (restore_project (empty_entropy ρ)).symm⟩

theorem basic_iff {n : ℕ} {S : Finset (Fin n) → ℝ} :
    S ∈ basicCone n ↔ S ∅ = 0 ∧ project S ∈ paperBasic n := by
  change Basic S ↔ S ∅ = 0 ∧ Basic (restore (project S))
  exact ⟨fun h => ⟨h.empty, by rwa [restore_project h.empty]⟩,
    fun ⟨h, hb⟩ => by rwa [restore_project h] at hb⟩

theorem cones_equal_iff (n : ℕ) :
    quantumCone n = basicCone n ↔ paperQuantum n = paperBasic n := by
  constructor
  · intro eq
    ext t
    have e : restore t ∈ quantumCone n ↔ restore t ∈ basicCone n := by rw [eq]
    simpa only [quantum_iff, basic_iff, project_restore,
      show restore t ∅ = 0 by simp [restore], true_and] using e
  · intro eq
    ext S
    rw [quantum_iff, basic_iff, eq]

theorem cones_subset_iff (n : ℕ) :
    quantumCone n ⊆ basicCone n ↔ paperQuantum n ⊆ paperBasic n := by
  constructor
  · intro sub t ht
    have h : restore t ∈ quantumCone n := quantum_iff.mpr
      ⟨by simp [restore], by rwa [project_restore]⟩
    exact sub h
  · intro sub S h
    obtain ⟨hz, hs⟩ := quantum_iff.mp h
    exact basic_iff.mpr ⟨hz, sub hs⟩

theorem strict_scope :
    ConesDiffer ↔ ∀ n ≥ 28, paperQuantum n ⊂ paperBasic n := by
  unfold ConesDiffer
  simp only [Set.ssubset_iff_subset_ne, cones_subset_iff, ne_eq, cones_equal_iff]

/-- The premise is upstream Cones.lean's quantumCone_subset_basicCone. -/
theorem corollary_scope (sub : ∀ n, quantumCone n ⊆ basicCone n) :
    ConesDiffer ↔ ∀ n ≥ 28, paperQuantum n ≠ paperBasic n := by
  constructor
  · intro h n hn eq
    exact (h n hn).2 ((cones_equal_iff n).mpr eq).ge
  · intro h n hn
    exact ⟨sub n, fun back => h n hn ((cones_equal_iff n).mp (Set.Subset.antisymm (sub n) back))⟩

#print axioms positive_dim
#print axioms marginal_trace
#print axioms empty_marginal
#print axioms empty_entropy
#print axioms state_scope
#print axioms project_restore
#print axioms restore_project
#print axioms project_continuous
#print axioms restore_continuous
#print axioms independent_scope
#print axioms quantum_iff
#print axioms basic_iff
#print axioms cones_equal_iff
#print axioms cones_subset_iff
#print axioms strict_scope
#print axioms corollary_scope
end QuantumEntropy.Coordinates
