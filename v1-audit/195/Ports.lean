import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel

open Finset
namespace Ports
variable {K : Type} [Field K]

/-- The two fictitious boundary entries are indexed by 0 and 4d+2.
An outside value is added at each port, indexed by 4i+1. -/
def run (a : K) (b : ℕ → K) : ℕ → K
  | 0 => 0
  | 1 => a
  | i+2 => -run a b i - if i % 4 = 0 then b (i/4) else 0

theorem run_step (a : K) (b : ℕ → K) (i : ℕ) :
    run a b (i+2) = -run a b i - if i % 4 = 0 then b (i/4) else 0 := by rw [run]

def Equations (d : ℕ) (a : K) (b z : ℕ → K) : Prop :=
  z 0 = 0 ∧ z 1 = a ∧
  (∀ i ≤ 4*d, z (i+2) = -z i - if i % 4 = 0 then b (i/4) else 0) ∧
  (∀ i, 4*d+2 ≤ i → z i = 0)

theorem propagation (a : K) (b : ℕ → K) (j : ℕ) :
    run a b (4*j+1) = a ∧ run a b (4*j+2) = -∑ i ∈ range (j+1), b i := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    have next (i : ℕ) : run a b (i+2) = -run a b i - if i % 4 = 0 then b (i/4) else 0 := by rw [run]
    constructor
    · rw [show 4*(j+1)+1 = (4*j+1+2)+2 by omega, next, if_neg (by omega), next (4*j+1), if_neg (by omega), ih.1]
      simp
    · rw [show 4*(j+1)+2 = (4*j+2+2)+2 by omega, next, if_pos (by omega),
        show (4*j+2+2)/4 = j+1 by omega, next (4*j+2), if_neg (by omega), ih.2, sum_range_succ b (j+1)]
      abel

theorem determined {a : K} {b z : ℕ → K} {d : ℕ} (h : Equations d a b z) :
    ∀ i, i ≤ 4*d+2 → z i = run a b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    match i with
    | 0 => exact h.1
    | 1 => exact h.2.1
    | j+2 => rw [h.2.2.1 j (by omega), ih j (by omega) (by omega), run_step a b j]

theorem ports {a : K} {b z : ℕ → K} {d : ℕ} (h : Equations d a b z) (j : ℕ) (hj : j ≤ d) :
    z (4*j+1) = a := (determined h _ (by omega)).trans (propagation a b j).1

theorem end_condition {a : K} {b z : ℕ → K} {d : ℕ} (h : Equations d a b z) :
    ∑ i ∈ range (d+1), b i = 0 := by
  have e := (determined h (4*d+2) le_rfl).trans (propagation a b d).2
  rw [h.2.2.2 _ le_rfl] at e
  simpa using e.symm

def fill (d : ℕ) (a : K) (b : ℕ → K) (i : ℕ) : K := if i ≤ 4*d+1 then run a b i else 0

theorem fills {a : K} {b : ℕ → K} {d : ℕ} (h : ∑ i ∈ range (d+1), b i = 0) :
    Equations d a b (fill d a b) := by
  refine ⟨by simp [fill,run], by simp [fill,run], ?_, fun i hi => if_neg (by omega)⟩
  intro i hi
  unfold fill
  rw [if_pos (by omega : i ≤ 4*d+1)]
  by_cases small : i+2 ≤ 4*d+1
  · rw [if_pos small,run_step a b i]
  rw [if_neg small, ← run_step a b i, show i = 4*d by omega, (propagation a b d).2,h,neg_zero]

theorem unique {a : K} {b z : ℕ → K} {d : ℕ} (h : Equations d a b z) :
    z = fill d a b := by
  funext i
  unfold fill
  split
  · exact determined h _ (by omega)
  · exact h.2.2.2 i (by omega)

variable {V : Type} (d : V → ℕ) (mate : V → ℕ → V × ℕ)
def Lift (x : V → K) (z : V → ℕ → K) : Prop :=
  ∀ v, Equations (d v) (x v) (fun i => z (mate v i).1 (4*(mate v i).2+1)) (z v)

/-- Valid ports are numbered from 0 to d v. Extend the matching arbitrarily
on unused indices, sending them to valid ports, e.g. (v,0). -/
theorem projection (hm : ∀ v i, (mate v i).2 ≤ d (mate v i).1) (x : V → K) :
    (∃! z, Lift d mate x z) ↔ ∀ v, ∑ i ∈ range (d v+1), x (mate v i).1 = 0 := by
  let b (v : V) (i : ℕ) := x (mate v i).1
  have lower (z : V → ℕ → K) (h : Lift d mate x z) (v : V) :
      Equations (d v) (x v) (b v) (z v) := by
    have e : (fun i => z (mate v i).1 (4*(mate v i).2+1)) = b v :=
      funext fun i => ports (h _) _ (hm v i)
    exact e ▸ h v
  constructor
  · rintro ⟨z,hz,_⟩ v
    exact end_condition (lower z hz v)
  · intro h
    let z v := fill (d v) (x v) (b v)
    have good (v : V) : Equations (d v) (x v) (b v) (z v) := fills (h v)
    refine ⟨z, fun v => ?_, fun y hy => funext fun v => unique (lower y hy v)⟩
    have e : (fun i => z (mate v i).1 (4*(mate v i).2+1)) = b v :=
      funext fun i => ports (good _) _ (hm v i)
    rw [e]
    exact good v

/-- The diagonal scalar and the top-right block of the square matrix. -/
theorem isolate [DecidableEq K] (p : K) (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [Module K A] [Module K B] (M : B →ₗ[K] A) (x : A) (y : B) :
    (p • x + M y = 0 ∧ p • y = 0) ↔
      if p = 0 then M y = 0 else x = 0 ∧ y = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  rw [if_neg hp]
  constructor
  · rintro ⟨h,hy⟩
    have z := (smul_eq_zero.mp hy).resolve_left hp
    rw [z, map_zero,add_zero] at h
    exact ⟨(smul_eq_zero.mp h).resolve_left hp,z⟩
  · rintro ⟨rfl,rfl⟩
    simp

#print axioms run_step
#print axioms propagation
#print axioms determined
#print axioms ports
#print axioms end_condition
#print axioms fills
#print axioms unique
#print axioms projection
#print axioms isolate
end Ports
