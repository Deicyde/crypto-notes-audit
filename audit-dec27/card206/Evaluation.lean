import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.SMul

/- Polynomial evaluation on an arbitrary field. Injectivity suffices for the
   upper bound on the zero set. Nonzero evaluation points suffice to realize
   every small set of zeros while fixing the constant coefficient. -/
noncomputable section
namespace Audit206
open Polynomial
open scoped Classical

variable {F : Type} [Field F] {k n : ℕ}

def evalCode (k : ℕ) (a : Fin n → F) : (Fin k → F) →ₗ[F] (Fin n → F) where
  toFun x i := (ofFn k x).eval (a i)
  map_add' x y := by
    funext i
    rw [map_add, eval_add, Pi.add_apply]
  map_smul' c x := by
    funext i
    rw [map_smul, eval_smul, RingHom.id_apply, Pi.smul_apply]

theorem evalCode_apply (k : ℕ) (a : Fin n → F) (x : Fin k → F) (i : Fin n) :
    evalCode k a x i = ∑ l : Fin k, x l * a i ^ l.val := by
  change (ofFn k x).eval (a i) = _
  rw [ofFn_eq_sum_monomial, eval_finsetSum]
  exact Finset.sum_congr rfl fun _ _ => eval_monomial

theorem roots_bound {a : Fin n → F} (ha : Function.Injective a)
    (x : Fin k → F) (j : Fin k) (hj : x j = 1)
    [DecidablePred (fun i => evalCode k a x i = 0)] :
    ((Finset.univ : Finset (Fin n)).filter fun i => evalCode k a x i = 0).card < k := by
  let Z := (Finset.univ : Finset (Fin n)).filter fun i => evalCode k a x i = 0
  by_contra! many
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_le j.val |>.trans_lt j.isLt)
  have bound : (ofFn k x).natDegree < Fintype.card Z := by
    rw [Fintype.card_coe]
    exact (ofFn_natDegree_lt hk x).trans_le many
  have zero : ofFn k x = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Z => a i)
      (fun _ _ eq => Subtype.ext (ha eq)) (fun i => (Finset.mem_filter.mp i.2).2) bound
  have h := ofFn_coeff_eq_val_of_lt x j.isLt
  rw [zero, coeff_zero, hj] at h
  exact zero_ne_one h

theorem vanishes_on {a : Fin n → F} (ha : ∀ i, a i ≠ 0)
    (T : Finset (Fin n)) (small : T.card < k) (hk : 0 < k) :
    ∃ x : Fin k → F, x ⟨0, hk⟩ = 1 ∧ ∀ i ∈ T, evalCode k a x i = 0 := by
  let p : F[X] := ∏ i ∈ T, (X - C (a i))
  have degree_bound : p.natDegree ≤ T.card := by
    unfold p
    exact (natDegree_prod_le T (fun i => X - C (a i))).trans (by simp)
  have nonzero : p.eval 0 ≠ 0 := by
    unfold p
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa using ha i
  let q := C (p.eval 0)⁻¹ * p
  have degree_q : q.natDegree < k := by
    unfold q
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_C, zero_add]
    exact degree_bound.trans_lt small
  refine ⟨toFn k q, ?_, ?_⟩
  · change q.coeff 0 = 1
    rw [coeff_zero_eq_eval_zero]
    unfold q
    rw [eval_mul, eval_C, inv_mul_cancel₀ nonzero]
  · intro i hi
    change (ofFn k (toFn k q)).eval (a i) = 0
    rw [ofFn_comp_toFn_eq_id_of_natDegree_lt degree_q]
    have root : p.eval (a i) = 0 := by
      unfold p
      rw [eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    unfold q
    rw [eval_mul, root, mul_zero]

#print axioms evalCode_apply
#print axioms roots_bound
#print axioms vanishes_on
end Audit206
end
