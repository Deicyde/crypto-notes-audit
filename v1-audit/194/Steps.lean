noncomputable section
namespace RelationGap
open Subgroup
open scoped commutatorElement

-- The first three terms of the derived series, retaining the length
-- from the proof of solvability in Group/Matrices.lean.
theorem three_steps : derivedSeries SL₂₃ 3 = ⊥ := by
  have quat : ∀ x, SL₂₃.retraction x = 1 → ∀ y, SL₂₃.retraction y = 1 →
      ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = SL₂₃.z := by decide +kernel
  have first : derivedSeries SL₂₃ 1 ≤ SL₂₃.retraction.ker := Abelianization.commutator_subset_ker _
  have second : derivedSeries SL₂₃ 2 ≤ center SL₂₃ := commutator_le.2 fun x hx y hy => by
    rcases quat x (first hx) y (first hy) with h | h <;> rw [h]
    exacts [one_mem _, mem_center_iff.2 SL₂₃.z_central]
  exact le_bot_iff.1 <| commutator_le.2 fun x _ y hy =>
    commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 (second hy) x)

namespace Tape

def layer (P : Subgroup G) (i : ℕ) : Subgroup G := (derivedSeries P i).map P.subtype

theorem layer_zero (P : Subgroup G) : layer P 0 = P := by
  ext g
  exact ⟨fun ⟨x,_,hx⟩ => hx ▸ (show P.subtype x ∈ P from x.2), fun h => ⟨⟨g,h⟩,mem_top _,rfl⟩⟩

theorem layer_succ (P : Subgroup G) (i : ℕ) : layer P (i+1) = ⁅layer P i, layer P i⁆ := by
  rw [layer, derivedSeries_succ, map_commutator]
  rfl

theorem layer_add (P : Subgroup G) (i j : ℕ) : layer P (i+j) = layer (layer P i) j := by
  induction j with
  | zero => exact (layer_zero _).symm
  | succ j ih => rw [← Nat.add_assoc, layer_succ, layer_succ (layer P i), ih]

theorem layer_le (P : Subgroup G) (i : ℕ) : layer P i ≤ P := by
  rintro _ ⟨x,_,rfl⟩
  exact x.2

theorem layer_conj {P : Subgroup G} {g h : G} {i : ℕ} (hg : g ∈ P) (hh : h ∈ layer P i) :
    g * h * g⁻¹ ∈ layer P i := by
  obtain ⟨x,hx,rfl⟩ := hh
  let y : P := ⟨g,hg⟩
  exact ⟨y*x*y⁻¹, (derivedSeries_normal P i).conj_mem x hx y, rfl⟩

-- Once every element leaves the cells strictly to the left alone, the
-- multiplier at the next position is a homomorphism on the subgroup.
def front {P : Subgroup G} {m : ℤ} (h : P ≤ rightOf m) (s : Tape ℤ) (i : ℤ)
    (hi : i < s.head + (m + 1)) : P →* SL₂₃ :=
  .mk' (fun g => multiplier g s i) fun x y => by
    rw [coe_mul, multiplier_mul,
      multiplier_congr x.1 (s' := s) (by simp [head_smul, (h y.2).1]) fun j hj => (h y.2).2 s j (by omega)]

theorem advance {P : Subgroup G} {m : ℤ} (h : P ≤ rightOf m) : layer P 3 ≤ rightOf (m+1) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨(h x.2).1, fun s i hi => ?_⟩
  have one : front h s i hi x ∈ derivedSeries SL₂₃ 3 :=
    map_derivedSeries_le_derivedSeries (front h s i hi) 3 ⟨x,hx,rfl⟩
  rw [three_steps,mem_bot] at one
  exact mul_inv_eq_one.1 one

theorem advance_many {P : Subgroup G} {m : ℤ} (h : P ≤ rightOf m) (k : ℕ) :
    layer P (3*k) ≤ rightOf (m+k) := by
  induction k with
  | zero => simpa [layer_zero]
  | succ k ih =>
    rw [Nat.mul_succ, layer_add]
    simpa [add_assoc] using advance ih

theorem a_outside : G.a ∉ rightOf 0 := by
  intro h
  have bad := h.2 (blank ℤ) (-1) (by simp [blank])
  have : SL₂₃.z = 1 := by simpa [blank,negate_apply] using bad
  exact (by decide +kernel : SL₂₃.z ≠ 1) this

theorem cutoff {P : Subgroup G} {m : ℤ} (h : P ≤ rightOf m) (k : ℕ) (hk : 0 ≤ m+k) :
    G.a ∉ layer P (3*k) := fun ha => a_outside (rightOf_anti hk (advance_many h k ha))

theorem exclude {P : Subgroup G} (fg : P.FG) [Group.IsPerfect P] : G.a ∉ P := by
  obtain ⟨m,hm⟩ := exists_le_rightOf fg (commutator_eq_self.ge.trans (commutator_mono le_top le_top))
  have stays (n : ℕ) : layer P n = P := by
    induction n with
    | zero => exact layer_zero _
    | succ n ih => rw [layer_succ, ih, commutator_eq_self]
  simpa only [stays] using cutoff hm (-m).toNat (by omega)

end Tape
end RelationGap
end
