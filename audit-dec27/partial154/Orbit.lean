import Mathlib

/- Dimension cost of a nonzero interaction across independent swaps.
   On a fixed-cardinality slice, repeated bits ensure that an even
   part can always be obtained by first moving the row within its orbit. -/
noncomputable section
namespace Audit154.Orbit
open Finset Module
variable {I W : Type} [DecidableEq I] [AddCommGroup W] [Module ℝ W]

def Mode (T : I → Module.End ℝ W) (s : Finset I) (v : W) : Prop :=
  ∀ i, T i v = if i ∈ s then v else -v

def Switch (T : I → Module.End ℝ W) : Prop :=
  ∀ i, ∀ v : W, v ≠ 0 → ∃ L : Module.End ℝ W,
    (∀ j, j ≠ i → ∀ w, T j (L w) = L (T j w)) ∧ L v + T i (L v) ≠ 0

theorem modes (T : I → Module.End ℝ W)
    (invol : ∀ i v, T i (T i v) = v)
    (comm : ∀ i j v, T j (T i v) = T i (T j v))
    (move : Switch T) (seed : ∃ v, v ≠ 0 ∧ ∀ i, T i v = -v)
    (s : Finset I) : ∃ v, v ≠ 0 ∧ Mode T s v := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v,hv,h⟩ := seed
    exact ⟨v,hv,fun i => by simp [h]⟩
  | @insert i s _ ih =>
    obtain ⟨v,hv,h⟩ := ih
    obtain ⟨L,hL,ne⟩ := move i v hv
    refine ⟨_,ne,fun j => ?_⟩
    by_cases eq : j = i
    · subst j
      rw [map_add, invol, ite_eq_left (mem_insert_self _ _), add_comm]
    rw [map_add, comm i j, hL j eq, h j]
    by_cases mem : j ∈ s <;> simp [eq,mem,add_comm]

omit [DecidableEq I] in
theorem switched_by_evaluation {X : Type} (W : Submodule ℝ (X → ℝ))
    (T : I → Module.End ℝ W)
    (transport : ∀ i (x : X), ∃ (L : Module.End ℝ W) (y : X),
      (∀ j, j ≠ i → ∀ w, T j (L w) = L (T j w)) ∧
      ∀ w : W, (L w).val y = w.val x ∧ (T i (L w)).val y = w.val x) :
    Switch T := by
  intro i v hv
  have nz : ∃ x, v.val x ≠ 0 := by
    by_contra! h
    exact hv (Subtype.ext (funext h))
  obtain ⟨x,hx⟩ := nz
  obtain ⟨L,y,comm,same⟩ := transport i x
  refine ⟨L,comm,fun zero => hx ?_⟩
  have e := congrArg (fun w : W => w.val y) zero
  change (L v).val y + (T i (L v)).val y = 0 at e
  rw [(same v).1, (same v).2] at e
  linarith

theorem select (T : I → Module.End ℝ W) (v : Finset I → W)
    (h : ∀ s, Mode T s (v s)) (s D : Finset I) :
    ∃ L : Module.End ℝ W, ∀ t, L (v t) = if (∀ i ∈ D, i ∈ s ↔ i ∈ t) then v t else 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, by simp⟩
  | @insert i D _ ih =>
    obtain ⟨L, hL⟩ := ih
    let P := if i ∈ s then LinearMap.id + T i else LinearMap.id - T i
    refine ⟨(1/2 : ℝ) • (P.comp L), ?_⟩
    intro t
    by_cases ok : ∀ j ∈ D, j ∈ s ↔ j ∈ t
    · rw [LinearMap.smul_apply, LinearMap.comp_apply, hL, ite_eq_left ok]
      have both : (∀ j ∈ insert i D, j ∈ s ↔ j ∈ t) ↔ (i ∈ s ↔ i ∈ t) := by
        rw [Finset.forall_mem_insert, and_iff_left ok]
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
        simp only [both] <;> simp [P,hs,ht,h t i] <;> module
    · have bad : ¬∀ j ∈ insert i D, j ∈ s ↔ j ∈ t :=
        fun g => ok (fun j hj => g j (mem_insert_of_mem hj))
      rw [LinearMap.smul_apply, LinearMap.comp_apply, hL, ite_eq_right ok, map_zero, smul_zero, ite_eq_right bad]

theorem independent [Fintype I] (T : I → Module.End ℝ W) (v : Finset I → W)
    (h : ∀ s, Mode T s (v s)) (ne : ∀ s, v s ≠ 0) : LinearIndependent ℝ v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c rel s
  obtain ⟨L,hL⟩ := select T v h s univ
  have one (t : Finset I) : L (v t) = if s = t then v t else 0 := by
    rw [hL]
    simp [Finset.ext_iff]
  have eq := congrArg L rel
  rw [map_sum, map_zero] at eq
  have z : c s • v s = 0 := by
    rw [sum_eq_single s] at eq
    · simpa only [map_smul,one,ite_true] using eq
    · intro t _ diff
      rw [map_smul,one,ite_eq_right (Ne.symm diff),smul_zero]
    · simp
  exact (smul_eq_zero.mp z).resolve_right (ne s)

theorem dimension [Fintype I] [FiniteDimensional ℝ W] (T : I → Module.End ℝ W)
    (invol : ∀ i v, T i (T i v) = v)
    (comm : ∀ i j v, T j (T i v) = T i (T j v))
    (move : Switch T) (seed : ∃ v, v ≠ 0 ∧ ∀ i, T i v = -v) :
    2 ^ Fintype.card I ≤ finrank ℝ W := by
  choose v ne h using modes T invol comm move seed
  simpa using (independent T v h ne).fintype_card_le_finrank

#print axioms modes
#print axioms switched_by_evaluation
#print axioms select
#print axioms independent
#print axioms dimension
end Audit154.Orbit
