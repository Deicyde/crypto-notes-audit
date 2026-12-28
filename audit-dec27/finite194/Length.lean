import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.RingTheory.IntegralDomain
import Mathlib.FieldTheory.Finite.Basic

/-! The two simultaneous thresholds for a changed attachment.
The product and powers can be evaluated in any endomorphism ring. -/
namespace WallFinite
open Function

def block {R : Type} [Ring R] (t : R) : ℕ → R
  | 0 => 1
  | k+1 => block t k * (t^(k+1) - 1)

def change {R : Type} [Ring R] (t : R) (r : ℕ) := 1 - block t (r-1) ^ r

theorem product_commutes {R : Type} [Ring R] (t : R) (k : ℕ) : Commute t (block t k) := by
  induction k with
  | zero => exact Commute.one_right _
  | succ k ih => exact ih.mul_right (((Commute.refl t).pow_right _).sub_right (Commute.one_right _))

variable {M : Type} [AddCommGroup M]

theorem end_pow (T : AddMonoid.End M) (k : ℕ) (x : M) : (T ^ k) x = T^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,iterate_succ_apply]
    exact ih (T x)

theorem kill (T : AddMonoid.End M) {j k : ℕ} (pos : 0 < j) (le : j ≤ k)
    {x : M} (fixed : (T ^ j) x = x) : block T k x = 0 := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    change block T k ((T^(k+1)) x - x) = 0
    rcases le.eq_or_lt with e|e
    · subst j
      rw [fixed,sub_self,map_zero]
    · apply ih (by omega)
      have c := (((Commute.refl T).pow_left j).pow_right (k+1)).eq
      have f : (T^j) ((T^(k+1)) x) = (T^(k+1)) ((T^j) x) := DFunLike.congr_fun c x
      rw [map_sub,f,fixed]

theorem unchanged (T : AddMonoid.End M) {j r : ℕ} (pos : 0 < j) (lt : j < r)
    {x : M} (fixed : (T ^ j) x = x) : change T r x = x := by
  have e := kill T pos (show j ≤ r-1 by omega) fixed
  have h : (block T (r-1)^r) x = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [pow_succ]
    change (block T (k+1-1)^k) (block T (k+1-1) x) = 0
    rw [e,map_zero]
  exact (congrArg (x - ·) h).trans (sub_zero x)

/-- A finite permuted set of generators with fewer than r elements.
No freeness assumption and no bound on the group they generate. -/
theorem generator_fixed {I : Type} [Fintype I] (s : Equiv.Perm I)
    {r : ℕ} (small : Fintype.card I < r) (T : AddMonoid.End M)
    (v : I → M) (eq : ∀ i, v (s i) = T (v i)) (i : I) :
    change T r (v i) = v i := by
  let j := minimalPeriod s i
  have hp : i ∈ periodicPts s := by rw [injective_iff_periodicPts_eq_univ.mp s.injective]; trivial
  have pos : 0 < j := minimalPeriod_pos_of_mem_periodicPts hp
  apply unchanged T pos (lt_of_le_of_lt minimalPeriod_le_card small)
  rw [end_pow,← (show Semiconj v s T from eq).iterate_right j i]
  exact congrArg v (isPeriodicPt_minimalPeriod s i)

theorem module_unchanged [Finite M] (T : AddMonoid.End M) (bij : Bijective T)
    {r : ℕ} (small : Nat.card M ≤ r) : change T r = 1 := by
  classical
  let _ := Fintype.ofFinite M
  let I := {x : M // x ≠ 0}
  let s := Equiv.ofBijective T bij
  let f : I → I := fun x => ⟨s x,fun eq => x.2 (s.injective (eq.trans (map_zero T).symm))⟩
  have inj : Injective f := fun _ _ h => Subtype.ext (s.injective (congrArg Subtype.val h))
  let a : Equiv.Perm I := Equiv.ofBijective f inj.bijective_of_finite
  have lt : Fintype.card I < r := by
    change Fintype.card {x : M // ¬ x = 0} < r
    rw [Fintype.card_subtype_compl (fun x => x = 0),Fintype.card_subtype_eq,← Nat.card_eq_fintype_card]
    have := Nat.card_pos (α:=M)
    omega
  ext x
  by_cases e : x = 0
  · subst x; exact map_zero _
  · exact generator_fixed a lt T Subtype.val (fun _ => rfl) ⟨x,e⟩

variable {K : Type} [Field K]

theorem survives_block {t : Kˣ} {r k : ℕ} (ord : orderOf t = r) (lt : k < r) :
    block (t : K) k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
    refine mul_ne_zero (ih (by omega)) (sub_ne_zero.mpr ?_)
    intro h
    have e : t^(k+1) = 1 := Units.ext ((Units.val_pow_eq_pow_val t _).trans h)
    have b := Nat.le_of_dvd (Nat.succ_pos k) (orderOf_dvd_of_pow_eq_one e)
    omega

theorem field_zero [Fintype K] (r : ℕ) (size : Fintype.card K = r+1) :
    ∃ t : Kˣ, orderOf t = r ∧ change (t : K) r = 0 := by
  obtain ⟨t,ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card,size,Nat.add_sub_cancel] at ord
  have pos := Fintype.one_lt_card (α:=K)
  have ne := survives_block (k:=r-1) ord (by omega)
  have h := FiniteField.pow_card_sub_one_eq_one _ ne
  rw [size,Nat.add_sub_cancel] at h
  exact ⟨t,ord,sub_eq_zero.mpr h.symm⟩

#print axioms product_commutes
#print axioms end_pow
#print axioms kill
#print axioms unchanged
#print axioms generator_fixed
#print axioms module_unchanged
#print axioms survives_block
#print axioms field_zero
end WallFinite
