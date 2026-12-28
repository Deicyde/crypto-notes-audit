import Support

/-!
A sharp profile for the part of a random face coming from the second weight.
Use only deletion, links and convexity of t log t. This file replaces the
MeanSize module in the second replay of the diameter proof.
-/

namespace PolyhedronDiameter
open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V] {K L R : Family V} {w σ μ : V → ℝ}

theorem audit_split (K : Family V) (x : V) (w : V → ℝ) :
    Z K w = Z (K.nonMemberSubfamily x) w + w x * Z (link K {x}) w := by
  unfold Z
  rw [← sum_filter_add_sum_filter_not K (x ∈ ·), add_comm, nonMemberSubfamily]
  congr 1
  rw [← sum_link, mul_sum]
  simp only [singleton_subset_iff, sdiff_singleton_eq_erase]
  exact sum_congr rfl fun U hU => (mul_prod_erase U w (mem_filter.1 hU).2).symm

theorem audit_delete (hK : IsComplex K) (x : V) : IsComplex (K.nonMemberSubfamily x) :=
  ⟨mem_nonMemberSubfamily.2 ⟨hK.empty_mem, notMem_empty x⟩, hK.isLowerSet.nonMemberSubfamily⟩

theorem audit_nest (hK : IsComplex K) (x : V) : link K {x} ⊆ K.nonMemberSubfamily x :=
  fun _ hU => mem_nonMemberSubfamily.2 ⟨hK.link_subset _ hU, disjoint_singleton_right.1 (mem_link.1 hU).1⟩

theorem audit_increment {A B y : ℝ} (le : B ≤ A) (hb : 0 ≤ B) (hy : 0 ≤ y) :
    A * log A + y * (B * log B) + (1 + y) * log (1 + y) * B ≤ (A + y * B) * log (A + y * B) := by
  rcases hb.eq_or_lt with e | pos
  · subst B
    simp
  have shift : (1 + y) * B * log ((1 + y) * B) =
      B * log B + y * (B * log B) + (1 + y) * log (1 + y) * B := by
    rw [log_mul (by positivity) pos.ne']
    ring
  rcases le.eq_or_lt with e | lt
  · rw [← e, show B + y * B = (1 + y) * B by ring]
    exact shift.symm.le
  let D := A - B + y * B
  have dp : 0 < D := add_pos_of_pos_of_nonneg (sub_pos.2 lt) (mul_nonneg hy hb)
  let a := (A - B) / D
  let b := (y * B) / D
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 le) dp.le
  have hb' : 0 ≤ b := div_nonneg (mul_nonneg hy hb) dp.le
  have unit : a + b = 1 := by rw [show a + b = D / D from (add_div _ _ _).symm, div_self dp.ne']
  have convex (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (sum : u + v = 1) :=
    convexOn_mul_log.2 (show B ∈ Set.Ici (0 : ℝ) from hb)
      (show A + y * B ∈ Set.Ici (0 : ℝ) from add_nonneg (hb.trans le) (mul_nonneg hy hb)) hu hv sum
  have left := convex b a hb' ha ((add_comm b a).trans unit)
  have right := convex a b ha hb' unit
  simp only [smul_eq_mul] at left right
  have u : b * B + a * (A + y * B) = A := by
    unfold a b
    field_simp
    unfold D
    ring
  have v : a * B + b * (A + y * B) = (1 + y) * B := by
    unfold a b
    field_simp
    unfold D
    ring
  rw [u] at left
  rw [v, shift] at right
  linarith only [left, right, congrArg (· * (B * log B)) unit,
    congrArg (· * ((A + y * B) * log (A + y * B))) unit]

theorem IsComplex.audit_profile (hK : IsComplex K) (hw : 0 ≤ w) (S : Finset V) :
    ∑ x ∈ S, (1 + w x) * log (1 + w x) * Z (link K {x}) w ≤ Z K w * Φ K w := by
  induction S using Finset.induction_on generalizing K with
  | empty => exact sum_empty.trans_le (mul_nonneg (Z_nonneg K hw) (hK.Φ_nonneg hw))
  | @insert x S hx ih =>
    have zero := ih (audit_delete hK x)
    have one : ∑ y ∈ S, (1 + w y) * log (1 + w y) * Z (link (link K {x}) {y}) w ≤
        Z (link K {x}) w * Φ (link K {x}) w := by
      by_cases hxK : {x} ∈ K
      · exact ih (hK.link hxK)
      · have vanish (y : V) : link (∅ : Family V) {y} = ∅ := by ext; simp
        simp [hK.link_eq_empty hxK, vanish]
    have expansion (y : V) (hy : y ∈ S) :
        Z (link K {y}) w = Z (link (K.nonMemberSubfamily x) {y}) w + w x * Z (link (link K {x}) {y}) w := by
      have ne : x ≠ y := fun e => hx (e.symm ▸ hy)
      have same : (link K {y}).nonMemberSubfamily x = link (K.nonMemberSubfamily x) {y} := by
        ext; simp [ne, and_assoc]
      rw [audit_split (link K {y}) x w, same, link_comm K {y} {x}]
    rw [sum_insert hx, Φ, audit_split K x w]
    apply le_trans _ (audit_increment (Z_mono (audit_nest hK x) hw) (Z_nonneg _ hw) (hw x))
    rw [add_comm]
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ (add_le_add zero (mul_le_mul_of_nonneg_left one (hw x)))
    rw [mul_sum, ← sum_add_distrib]
    apply le_of_eq
    exact sum_congr rfl fun y hy => by rw [expansion y hy]; ring

theorem IsComplex.audit_marked (hK : IsComplex K) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) :
    ∑ x, (1 + μ x) * log (1 + μ x) * Z (link K {x}) (σ + μ) ≤ Z K (σ + μ) * Φ K μ := by
  have given (T : Finset V) : ∑ x, (1 + μ x) * log (1 + μ x) * Z (link (link K T) {x}) μ ≤
      Z (link K T) μ * Φ K μ := by
    by_cases hT : T ∈ K
    · exact ((hK.link hT).audit_profile hμ univ).trans
        (mul_le_mul_of_nonneg_left ((hK.link hT).Φ_mono (hK.link_subset T) hμ) (Z_nonneg _ hμ))
    · have vanish (y : V) : link (∅ : Family V) {y} = ∅ := by ext; simp
      simp [hK.link_eq_empty hT, vanish]
  calc _ = ∑ T : Finset V, (∏ y ∈ T, σ y) * ∑ x, (1 + μ x) * log (1 + μ x) * Z (link (link K T) {x}) μ := by
        simp only [Z_add, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun T _ => sum_congr rfl fun x _ => by rw [link_comm, mul_left_comm]
    _ ≤ ∑ T : Finset V, (∏ y ∈ T, σ y) * (Z (link K T) μ * Φ K μ) :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (given T) (weight_nonneg hσ T)
    _ = _ := by simp only [Z_add, sum_mul, mul_assoc]

theorem IsComplex.mean_part_le (hK : IsComplex K) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) :
    ∑ x, μ x * Z (link K {x}) (σ + μ) ≤ Z K (σ + μ) * Φ K μ := by
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (Z_nonneg _ (add_nonneg hσ hμ)))
    (hK.audit_marked hσ hμ)
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (hμ x)
  have h := log_le_sub_one_of_pos (inv_pos.2 hp)
  rw [log_inv, le_sub_iff_add_le, ← one_div, le_div_iff₀ hp] at h
  linarith

end PolyhedronDiameter
