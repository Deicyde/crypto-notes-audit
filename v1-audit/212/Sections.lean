noncomputable section
namespace Froberg
open Module Submodule Matrix ModSquares PowerSeries

variable {F α ι : Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι] {n m d : ℕ}

-- One linear change of variables works for every section.
def addPoint (F : Type*) [Field F] [CharP F 2] (n : ℕ) : ModSquares F n →ₐ[F] ModSquares F (n+1) :=
  subst F (fun i => var F i.succ - var F 0) fun _ =>
    ModSquares.mul_self_eq_zero (d := 1) le_rfl (sub_mem (var_mem _) (var_mem _))

def coordinate (F : Type*) [Field F] (j : Fin (n+1)) : ModSquares F n :=
  Fin.cases 0 (var F) j

theorem coordinate_mem (j : Fin (n+1)) : coordinate F j ∈ forms F n 1 := by
  cases j using Fin.cases
  · exact zero_mem _
  · exact var_mem _

theorem addPoint_coordinate (j : Fin (n+1)) :
    addPoint F n (coordinate F j) = var F j - var F 0 := by
  cases j using Fin.cases <;> simp [coordinate, addPoint]

def takeSection (F : Type*) [Field F] [CharP F 2] (j : Fin (n+1)) : ModSquares F (n+1) →ₐ[F] ModSquares F n :=
  subst F (fun k => coordinate F k - coordinate F j) fun _ =>
    ModSquares.mul_self_eq_zero (d := 1) le_rfl (sub_mem (coordinate_mem _) (coordinate_mem _))

theorem linear_preserves_degree {l : ℕ} (φ : ModSquares F n →ₐ[F] ModSquares F l)
    (vars : ∀ i, φ (var F i) ∈ forms F l 1) {x} (hx : x ∈ forms F n d) : φ x ∈ forms F l d := by
  refine forms_le (E := (forms F l d).comap φ.toLinearMap) ?_ hx
  rintro T rfl
  clear hx
  change φ (mono F T) ∈ forms F l T.card
  induction T using Finset.induction_on with
  | empty => simpa [mono] using (mono_mem (F := F) (∅ : Finset (Fin l)))
  | @insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi, mono, Finset.prod_insert hi, map_mul, add_comm]
    exact SetLike.mul_mem_graded (vars i) ih

theorem addPoint_mem {x} (hx : x ∈ forms F n d) : addPoint F n x ∈ forms F (n+1) d :=
  linear_preserves_degree _ (fun i => by
    simp only [addPoint, subst_var]
    exact sub_mem (var_mem _) (var_mem _)) hx

theorem takeSection_left (j : Fin (n+1)) (x : ModSquares F n) :
    takeSection F j (addPoint F n x) = x := by
  have eq : ((takeSection F j).comp (addPoint F n)).comp (mk F n) = mk F n := by
    ext i
    change takeSection F j (addPoint F n (var F i)) = var F i
    simp [takeSection, addPoint, coordinate]
  obtain ⟨p, rfl⟩ := mk_surjective x
  exact DFunLike.congr_fun eq p

theorem takeSection_spans (j : Fin (n+1)) :
    IsSpanningHom (forms F (n+1)) (forms F n) (takeSection F j).toRingHom where
  map_smul c a := by simp
  mem := linear_preserves_degree _ (fun k => by
    simp only [takeSection, subst_var]
    exact sub_mem (coordinate_mem _) (coordinate_mem _))
  spans e E visit x hx := by
    have := visit _ (addPoint_mem hx)
    simpa [takeSection_left] using this

-- Every homogeneous monomial lifts modulo the selected variable.
theorem lift_mono (j : Fin (n+1)) (T : Finset (Fin (n+1))) :
    ∃ x ∈ forms F n T.card, ∃ y, mono F T = addPoint F n x + var F j * y := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simpa [mono] using (mono_mem (F := F) (∅ : Finset (Fin n))), 0, by simp [mono]⟩
  | @insert i T hi ih =>
    obtain ⟨x,hx,y,hy⟩ := ih
    refine ⟨(coordinate F i - coordinate F j) * x, ?_, var F i * y + addPoint F n x, ?_⟩
    · rw [Finset.card_insert_of_notMem hi, add_comm]
      exact SetLike.mul_mem_graded (sub_mem (coordinate_mem _) (coordinate_mem _)) hx
    · rw [show mono F (insert i T) = var F i * mono F T from Finset.prod_insert hi, hy,
        map_mul, map_sub, addPoint_coordinate, addPoint_coordinate]
      ring

theorem section_coefficients (A : α → Matrix ι ι (ModSquares F n)) (j : Fin (n+1)) :
    normalizedSeries (forms F (n+1)) (withVar (fun i => (A i).map (addPoint F n)) j) =
      normalizedSeries (forms F n) A := by
  have lower : normalizedSeries (forms F n) A ≼
      normalizedSeries (forms F (n+1)) (withVar (fun i => (A i).map (addPoint F n)) j) := by
    refine (takeSection_spans j).normalizedSeries_le ?_
    rintro (_ | i)
    · left
      ext a b
      simp [withVar, Matrix.one_apply, takeSection, apply_ite]
    · exact .inr ⟨i, by ext a b; exact takeSection_left j _⟩
  ext e
  refine le_antisymm ?_ (lower e)
  let θ := (addPoint F n).toLinearMap.compLeft ι
  simp only [normalizedSeries, coeff_mk]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  refine dimModulo_le_of_map (V := free (forms F n) ι e) θ (fun _ _ hv => mem_comap.1 (span_le.2 ?_ hv))
    fun E hE reached => vectors_le fun k =>
      forms_le (E := E.comap (.single F (fun _ => ModSquares F (n+1)) k)) fun T hT => ?_
  · rintro _ ⟨i,v,rfl⟩
    exact mem_comap.2 (subset_span ⟨some i, θ v, by ext; simp [θ, withVar, mulVec, dotProduct]⟩)
  change Pi.single k (mono F T) ∈ E
  obtain ⟨x,hx,y,hy⟩ := lift_mono (F := F) j T
  rw [hy, Pi.single_add]
  refine add_mem ?_ (hE (subset_span ⟨none, Pi.single k y, ?_⟩))
  · have eq : θ (Pi.single k x) = Pi.single k (addPoint F n x) := by
      ext l
      by_cases h : l = k <;> simp [θ,h]
    rw [← eq]
    exact reached _ (single_mem_vectors k (hT ▸ hx))
  · rw [withVar_none_mulVec, ← Pi.single_smul, smul_eq_mul]

def SquareZeroTuple.augmented (A : SquareZeroTuple F n m d) : SquareZeroTuple F (n+1) m d where
  size := A.size
  size_pos := A.size_pos
  matrix i := (addPoint F n).mapMatrix (A.matrix i)
  degree i a b := addPoint_mem (A.degree i a b)
  commute i l := (A.commute i l).map _
  mul_self i := by rw [← map_mul, A.mul_self, map_zero]

theorem SquareZeroTuple.all_sections (A : SquareZeroTuple F n m d) (j : Fin (n+1)) :
    A.augmented.seriesModulo j = A.series := section_coefficients A.matrix j

end Froberg
end
