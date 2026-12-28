import Closure
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.StdBasis

/- Countable lists for a finite family of linear observations. The columns
   of C lie over one countable subfield. Extracting a Hamel coefficient over
   that subfield therefore commutes with the measurements. -/
namespace Audit206
open Cardinal Set Module

variable {F B : Type} [Field F] {k n : ℕ}

theorem coefficient_field (C : (Fin k → F) →ₗ[F] (Fin n → F)) :
    ∃ K : Subfield F, Countable K ∧ ∀ l i, C (Pi.basisFun F (Fin k) l) i ∈ K := by
  let entries := fun p : Fin k × Fin n => C (Pi.basisFun F (Fin k) p.1) p.2
  refine ⟨Subfield.closure (range entries), ?_, fun l i =>
    Subfield.subset_closure (show entries (l, i) ∈ range entries from mem_range_self _)⟩
  apply mk_le_aleph0_iff.mp
  exact (Subfield.cardinalMk_closure_le_max _).trans
    (max_le (le_aleph0_iff_set_countable.mpr (countable_range entries)) le_rfl)

/-- The K-coordinate at a single basis element of the field can be taken
    either before or after applying C. Both sides are viewed in F. -/
theorem coefficient_commutes (C : (Fin k → F) →ₗ[F] (Fin n → F))
    (K : Subfield F) (hK : ∀ l i, C (Pi.basisFun F (Fin k) l) i ∈ K)
    (b : Basis B K F) (a : B) (x : Fin k → F) (i : Fin n) :
    C (fun l => (b.coord a (x l) : F)) i = (b.coord a (C x i) : F) := by
  have expand (v : Fin k → F) :
      C v i = ∑ l, C (Pi.basisFun F (Fin k) l) i * v l := by
    calc
      _ = C (∑ l, ((Pi.basisFun F (Fin k)).repr v) l • Pi.basisFun F (Fin k) l) i := by
        rw [Basis.sum_repr]
      _ = _ := by
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, Pi.basisFun_repr, mul_comm]
  rw [expand, expand x, map_sum]
  change _ = K.subtype (∑ l, b.coord a (C (Pi.basisFun F (Fin k) l) i * x l))
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  let c : K := ⟨C (Pi.basisFun F (Fin k) l) i, hK l i⟩
  change _ = K.subtype (b.coord a (c • x l))
  rw [map_smul, smul_eq_mul]
  exact (K.coe_mul c _).symm

theorem basis_span_countable (K : Subfield F) [Countable K] (b : Basis B K F)
    (s : Set B) (hs : s.Countable) :
    (Submodule.span (↥K) (b '' s) : Set F).Countable := by
  have : Countable s := countable_coe_iff.mpr hs
  rw [image_eq_range]
  exact countable_coe_iff.mp (inferInstance :
    Countable (Submodule.span (↥K) (range fun a : s => b a.1)))

/-- A fixed list for every observed tuple, with the successful observation
    allowed to depend on x. No linear independence of the test vectors is used. -/
theorem linear_lists (C : (Fin k → F) →ₗ[F] (Fin n → F)) (j : Fin k)
    (family : Set (Finset (Fin n))) (hne : family.Nonempty) (d : ℕ)
    (hF : #F ≤ ℵ_ (d : Ordinal))
    (hit : ∀ V : Finset (Fin k → F), V.card ≤ d → (∀ v ∈ V, v j = 1) →
      ∃ σ ∈ family, ∀ v ∈ V, ∃ i ∈ σ, C v i ≠ 0) :
    ∃ A : Finset (Fin n) → (Fin n → F) → Set F,
      (∀ σ w, (A σ w).Countable) ∧
      (∀ σ w w', (∀ i ∈ σ, w i = w' i) → A σ w = A σ w') ∧
      ∀ x, ∃ σ ∈ family, x j ∈ A σ (C x) := by
  classical
  obtain ⟨K, count, hK⟩ := coefficient_field C
  let I := Basis.ofVectorSpaceIndex (↥K) F
  let b : Basis I K F := Basis.ofVectorSpace (↥K) F
  have size : #I ≤ ℵ_ (d : Ordinal) := (mk_subtype_le (· ∈ I)).trans hF
  obtain ⟨enlarge, small, close⟩ := small_support_closure d size
  let seen (σ : Finset (Fin n)) (w : Fin n → F) := σ.biUnion fun i => (b.repr (w i)).support
  let A (σ : Finset (Fin n)) (w : Fin n → F) : Set F :=
    Submodule.span (↥K) (b '' enlarge (seen σ w))
  refine ⟨A, fun σ w => basis_span_countable K b _ (small (seen σ w)), ?_, ?_⟩
  · intro σ w w' eq
    have same : seen σ w = seen σ w' :=
      Finset.biUnion_congr rfl fun i hi => by rw [eq i hi]
    unfold A
    rw [same]
  intro x
  obtain ⟨U, sub, cap, force⟩ := close (b.repr (x j)).support
  suffices ∃ σ ∈ family, U ⊆ seen σ (C x) by
    obtain ⟨σ, hσ, covers⟩ := this
    exact ⟨σ, hσ, b.mem_span_image.mpr (force _ covers)⟩
  rcases U.eq_empty_or_nonempty with empty | _
  · obtain ⟨σ, hσ⟩ := hne
    exact ⟨σ, hσ, by rw [empty]; exact Finset.empty_subset _⟩
  let coeff (a : I) (l : Fin k) : F := b.coord a (x l)
  let test (a : I) := (coeff a j)⁻¹ • coeff a
  have unit (v : Fin k → F) (hv : v ∈ U.image test) : v j = 1 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    have nz : b.coord a (x j) ≠ 0 := Finsupp.mem_support_iff.mp (sub ha)
    have nz' : coeff a j ≠ 0 := fun e => nz (Subtype.ext e)
    exact inv_mul_cancel₀ nz'
  obtain ⟨σ, hσ, found⟩ := hit (U.image test) (Finset.card_image_le.trans cap) unit
  refine ⟨σ, hσ, ?_⟩
  intro a ha
  obtain ⟨i, hi, nonzero⟩ := found (test a) (Finset.mem_image_of_mem test ha)
  refine Finset.mem_biUnion.mpr ⟨i, hi, Finsupp.mem_support_iff.mpr ?_⟩
  intro zero
  have vanishes : C (coeff a) i = 0 := by
    rw [show C (coeff a) i = (b.coord a (C x i) : F) from coefficient_commutes C K hK b a x i,
      Basis.coord_apply, zero]
    rfl
  exact nonzero (by unfold test; rw [map_smul, Pi.smul_apply, vanishes, smul_zero])

#print axioms coefficient_field
#print axioms coefficient_commutes
#print axioms basis_span_countable
#print axioms linear_lists
end Audit206
