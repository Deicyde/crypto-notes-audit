import Weighted

/-!
A coordinate proof of the intersection estimate. Retain the contribution
from the last coordinate, which can be chosen arbitrarily.
-/
namespace PolyhedronDiameter
open Finset Real

variable {V : Type*} [DecidableEq V] [Fintype V] {L R : Family V} {w : V → ℝ}

noncomputable def audit_gap (K : Family V) (w : V → ℝ) (x : V) :=
  Z (K.nonMemberSubfamily x) w - Z (link K {x}) w

theorem audit_pair_step (hL : IsComplex L) (hR : IsComplex R) (hw : 0 ≤ w)
    (S : Finset V) (x : V) (hx : x ∉ S) (sl : ∀ U ∈ L, U ⊆ insert x S) (sr : ∀ U ∈ R, U ⊆ insert x S)
    (prior : ∀ {A B : Family V}, IsComplex A → IsComplex B → (∀ U ∈ A, U ⊆ S) → (∀ U ∈ B, U ⊆ S) →
      Z A w * Z B w ≤ Z (A ∩ B) w * ∏ y ∈ S, (1 + w y)) :
    Z L w * Z R w + w x * audit_gap L w x * audit_gap R w x ≤
      Z (L ∩ R) w * ∏ y ∈ insert x S, (1 + w y) := by
  have smaller {K : Family V} (sub : ∀ U ∈ K, U ⊆ insert x S) :
      ∀ U ∈ K.nonMemberSubfamily x, U ⊆ S := by
    intro U hU y hy
    obtain ⟨h, miss⟩ := mem_nonMemberSubfamily.1 hU
    exact (mem_insert.1 (sub U h hy)).resolve_left (fun e => miss (e ▸ hy))
  have zero := prior (audit_delete hL x) (audit_delete hR x) (smaller sl) (smaller sr)
  have one : Z (link L {x}) w * Z (link R {x}) w ≤
      Z (link L {x} ∩ link R {x}) w * ∏ y ∈ S, (1 + w y) := by
    have nonneg := mul_nonneg (Z_nonneg (link L {x} ∩ link R {x}) hw)
      (prod_nonneg (s := S) (f := fun y => 1 + w y) fun y _ => add_nonneg zero_le_one (hw y))
    by_cases l : {x} ∈ L
    · by_cases r : {x} ∈ R
      · exact prior (hL.link l) (hR.link r) (fun U hu => smaller sl U (audit_nest hL x hu))
          (fun U hu => smaller sr U (audit_nest hR x hu))
      · exact le_trans (by rw [hR.link_eq_empty r, Z_empty, mul_zero]) nonneg
    · exact le_trans (by rw [hL.link_eq_empty l, Z_empty, zero_mul]) nonneg
  have d : (L ∩ R).nonMemberSubfamily x = L.nonMemberSubfamily x ∩ R.nonMemberSubfamily x := by
    ext; simp; tauto
  have l : link (L ∩ R) {x} = link L {x} ∩ link R {x} := by
    ext; simp; tauto
  rw [audit_split L x, audit_split R x, audit_split (L ∩ R) x, d, l, prod_insert hx]
  unfold audit_gap
  have both := mul_le_mul_of_nonneg_left (add_le_add zero (mul_le_mul_of_nonneg_left one (hw x)))
    (add_nonneg zero_le_one (hw x))
  linarith only [both]

theorem audit_harris (hw : 0 ≤ w) (S : Finset V) (hL : IsComplex L) (hR : IsComplex R)
    (sl : ∀ U ∈ L, U ⊆ S) (sr : ∀ U ∈ R, U ⊆ S) :
    Z L w * Z R w ≤ Z (L ∩ R) w * ∏ y ∈ S, (1 + w y) := by
  induction S using Finset.induction_on generalizing L R with
  | empty =>
    have eq (K : Family V) (hK : IsComplex K) (sub : ∀ U ∈ K, U ⊆ ∅) : K = {∅} := by
      ext U
      rw [mem_singleton]
      exact ⟨fun h => subset_empty.1 (sub U h), fun h => h.symm ▸ hK.empty_mem⟩
    rw [eq L hL sl, eq R hR sr]
    simp [Z]
  | @insert x S hx ih =>
    have gap {K : Family V} (hK : IsComplex K) : 0 ≤ audit_gap K w x :=
      sub_nonneg.2 (Z_mono (audit_nest hK x) hw)
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hw x) (gap hL)) (gap hR))).trans
      (audit_pair_step hL hR hw S x hx sl sr ih)

theorem audit_excess (hL : IsComplex L) (hR : IsComplex R) (hw : 0 ≤ w) (x : V) :
    Z L w * Z R w + w x * audit_gap L w x * audit_gap R w x ≤
      Z (L ∩ R) w * ∏ y, (1 + w y) := by
  have full : insert x (univ.erase x) = univ := insert_erase (mem_univ x)
  have sub (U : Finset V) : U ⊆ insert x (univ.erase x) := by rw [full]; exact subset_univ U
  have b := audit_pair_step hL hR hw (univ.erase x) x (notMem_erase _ _) (fun U _ => sub U)
    (fun U _ => sub U) (audit_harris hw _)
  rwa [full] at b

theorem le_Φ_inter (hL : IsComplex L) (hR : IsComplex R) (hw : 0 ≤ w) :
    Φ L w + Φ R w - ∑ x, w x ≤ Φ (L ∩ R) w := by
  have bound := audit_harris hw univ hL hR (fun U _ => subset_univ U) (fun U _ => subset_univ U)
  have pos := (hL.inter hR).Z_pos hw
  have h := log_le_log (mul_pos (hL.Z_pos hw) (hR.Z_pos hw))
    (bound.trans (mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum _ hw) pos.le))
  rw [log_mul (hL.Z_pos hw).ne' (hR.Z_pos hw).ne', log_mul pos.ne' (exp_pos _).ne', log_exp] at h
  exact sub_le_iff_le_add.2 h

end PolyhedronDiameter
