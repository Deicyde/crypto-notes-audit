import Classify
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Minimal positive real order of the ten interval equations. -/

noncomputable section
namespace Rank208.Clifford
open Module Module.End

section RealOperators
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Multiplication by the conjugate yields the positive real quaternion norm. -/
theorem real_coefficients {x y : End ℝ V} (hx : x*x = (-2:ℝ) • (1 : End ℝ V))
    (hy : y*y = (-10:ℝ) • (1 : End ℝ V)) (xy : J x y = 0)
    {v : V} (hv : v ≠ 0) {s t u z : ℝ}
    (h : s • v + t • x v + u • y v + z • x (y v) = 0) :
    s = 0 ∧ t = 0 ∧ u = 0 ∧ z = 0 := by
  have xx (w : V) : x (x w) = (-2:ℝ) • w := DFunLike.congr_fun hx w
  have yy (w : V) : y (y w) = (-10:ℝ) • w := DFunLike.congr_fun hy w
  have yx (w : V) : y (x w) = -(x (y w)) := DFunLike.congr_fun (reversed (flipped xy)) w
  let w := s • v + t • x v + u • y v + z • x (y v)
  have hw : w = 0 := h
  have norm : (s^2 + 2*t^2 + 10*u^2 + 20*z^2) • v = 0 := by
    calc
      _ = s • w - t • x w - u • y w - z • x (y w) := by
        unfold w
        simp only [map_add, map_smul, map_neg, xx, yy, yx]
        module
      _ = 0 := by simp [hw]
  have hn := (smul_eq_zero.mp norm).resolve_right hv
  have hs := sq_nonneg s
  have ht := sq_nonneg t
  have hu := sq_nonneg u
  have hz := sq_nonneg z
  refine ⟨?_,?_,?_,?_⟩ <;> apply sq_eq_zero_iff.mp <;> nlinarith only [hn,hs,ht,hu,hz]

theorem real_independent {x y : End ℝ V} (hx : x*x = (-2:ℝ) • (1 : End ℝ V))
    (hy : y*y = (-10:ℝ) • (1 : End ℝ V)) (xy : J x y = 0)
    {v : V} (hv : v ≠ 0) : LinearIndependent ℝ (![v,x v,y v,x (y v)] : Fin 4 → V) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f rel i
  simp [Fin.sum_univ_four] at rel
  obtain ⟨hs,ht,hu,hz⟩ := real_coefficients hx hy xy hv rel
  fin_cases i
  exacts [hs,ht,hu,hz]

variable [FiniteDimensional ℝ V]

theorem real_fixed {a x y : End ℝ V} (hx : x*x = (-2:ℝ) • (1 : End ℝ V))
    (hy : y*y = (-10:ℝ) • (1 : End ℝ V)) (xy : J x y = 0)
    (ax : a*x = x*a) (ay : a*y = y*a) (pos : 0 < finrank ℝ (a.eigenspace 1)) :
    4 ≤ finrank ℝ (a.eigenspace 1) := by
  let S := a.eigenspace 1
  have keeps (w : End ℝ V) (h : a*w = w*a) : ∀ u ∈ S, w u ∈ S := by
    intro u hu
    rw [mem_eigenspace_iff, one_smul] at hu ⊢
    have eq := DFunLike.congr_fun h u
    change a (w u) = w (a u) at eq
    rw [eq,hu]
  let X : End ℝ S := x.restrict (keeps x ax)
  let Y : End ℝ S := y.restrict (keeps y ay)
  have XX : X*X = (-2:ℝ) • (1 : End ℝ S) := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact DFunLike.congr_fun hx u.val
  have YY : Y*Y = (-10:ℝ) • (1 : End ℝ S) := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact DFunLike.congr_fun hy u.val
  have anti : J X Y = 0 := by
    unfold J at xy ⊢
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact DFunLike.congr_fun xy u.val
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  simpa using (real_independent XX YY anti hv).fintype_card_le_finrank

theorem real_lower {a b c d : End ℝ V} (h : Intervals a b c d)
    (pos : 0 < finrank ℝ V) : 8 ≤ finrank ℝ V := by
  obtain ⟨p,q,pp,qq,ac,ap,aq,cp,cq,pq⟩ := orthogonal h
  have hp : (c*p)*(c*p) = (-2 : ℝ) • (1 : End ℝ V) := by
    rw [reduce_product p h.hc cp, ← pow_two, pp, ← Algebra.algebraMap_eq_smul_one, map_neg, map_ofNat]
  have hq : (c*q)*(c*q) = (-10 : ℝ) • (1 : End ℝ V) := by
    rw [reduce_product q h.hc cq, ← pow_two, qq, ← Algebra.algebraMap_eq_smul_one, map_neg, map_ofNat]
  have anti : J (c*p) (c*q) = 0 := by
    rw [J, reduce_product q h.hc cp, reduce_product p h.hc cq, ← neg_add, ← J, pq, neg_zero]
  have cc : c*c = (1 : ℝ) • (1 : End ℝ V) := by rw [← pow_two,h.hc,one_smul]
  have hn := (halves h.ha cc one_ne_zero ac).2
  have hh := real_fixed hp hq anti (comm_product ac ap) (comm_product ac aq) (by omega)
  omega

end RealOperators

theorem real_matrix_lower {r : ℕ} {a b c d : Matrix (Fin r) (Fin r) ℝ}
    (h : Intervals a b c d) (pos : 0 < r) : 8 ≤ r := by
  let φ : Matrix (Fin r) (Fin r) ℝ →+* End ℝ (Fin r → ℝ) :=
    Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom
  simpa using real_lower (map_intervals φ h) (by simpa using pos)

/-- Forget complex scalars on the explicit order-four witness. -/
theorem real_eight : ∃ a b c d : Matrix (Fin 8) (Fin 8) ℝ, Intervals a b c d := by
  obtain ⟨a,b,c,d,h⟩ := gamma_exists
  let φ : M4 →+* End ℂ (Fin 4 → ℂ) := Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom
  let ρ : End ℂ (Fin 4 → ℂ) →+* End ℝ (Fin 4 → ℂ) :=
    { toFun := fun f => f.restrictScalars ℝ
      map_one' := rfl
      map_zero' := rfl
      map_add' := by intros; rfl
      map_mul' := by intros; rfl }
  have h8 : finrank ℝ (Fin 4 → ℂ) = 8 := by
    rw [Module.finrank_pi_fintype]
    norm_num
  let e := Module.finBasisOfFinrankEq ℝ (Fin 4 → ℂ) h8
  let ψ : End ℝ (Fin 4 → ℂ) →+* Matrix (Fin 8) (Fin 8) ℝ :=
    (LinearMap.toMatrixAlgEquiv e).toRingEquiv.toRingHom
  exact ⟨_,_,_,_,map_intervals (ψ.comp (ρ.comp φ)) h⟩

theorem least_real : IsLeast {r : ℕ | 0 < r ∧
    ∃ a b c d : Matrix (Fin r) (Fin r) ℝ, Intervals a b c d} 8 := by
  refine ⟨⟨by decide, real_eight⟩,?_⟩
  rintro r ⟨hr,_,_,_,_,h⟩
  exact real_matrix_lower h hr

#print axioms real_coefficients
#print axioms real_independent
#print axioms real_fixed
#print axioms real_lower
#print axioms real_matrix_lower
#print axioms real_eight
#print axioms least_real

end Rank208.Clifford

namespace Rank208
open FourierGrowth Clifford

/-- Exact positive order for the five-bit completion problem over the reals. -/
theorem real_sharp :
    IsLeast {r : ℕ | 0 < r ∧ ∃ P : Poly ℝ r, Good P} 8 := by
  constructor
  · obtain ⟨a,b,c,d,h⟩ := real_eight
    obtain ⟨P,hp,_⟩ := realize h
    exact ⟨by decide,P,hp⟩
  · rintro r ⟨hr,P,hp⟩
    let f := fun i => valueAt P (point 5 i)
    have idem (i) : f i * f i = f i := hp.2.1 _
    obtain ⟨h,_⟩ := intervals (f := f) idem (full_table hp)
    exact real_matrix_lower h hr

#print axioms real_sharp

end Rank208
end
