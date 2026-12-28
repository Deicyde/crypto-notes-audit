import Walsh
import Mathlib.Order.Bounds.Basic

/-! Parity of integer measurements and the minimum of a diagonal sum of
squares over each fibre. The admissible lifts can be constrained by any
predicate, including integral conservation at every vertex. -/
namespace Edge180
open Finset
variable {I X : Type} [Fintype I]

def parity (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1

theorem parity_add (a b : ℤ) : parity (a+b) = parity a * parity b := by
  unfold parity
  split_ifs <;> omega

theorem parity_same (a b : ℤ) : parity a = parity b ↔ ∃ c : ℤ, a-b = c+c := by
  constructor
  · intro h
    refine ⟨(a-b)/2, ?_⟩
    unfold parity at h
    split_ifs at h <;> omega
  · rintro ⟨c,h⟩
    unfold parity
    split_ifs <;> omega

theorem lower (a : ℤ) : 1 - parity a ≤ 2 * (a * a) := by
  by_cases h : a = 0
  · subst a; decide
  · have : 0 < a * a := mul_self_pos.mpr h
    unfold parity
    split <;> omega

theorem attained (a : ℤ) (h : -1 ≤ a ∧ a ≤ 1) :
    1 - parity a = 2 * (a * a) := by
  rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl|rfl|rfl <;> decide

def energy (w : I → ℤ) (a : I → ℤ) : ℤ := ∑ i, w i * (a i * a i)

variable [AddCommGroup X]

def realizes (u : I → Sign X) (x : X) (a : I → ℤ) :=
  ∀ i, parity (a i) = (u i).val x

theorem lower_bound (w : I → ℤ) (hw : ∀ i, 0 ≤ w i)
    (u : I → Sign X) (x : X) (a : I → ℤ) (ha : realizes u x a) :
    table u w x ≤ 2 * energy w a := by
  rw [energy,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← ha i, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (lower _) (hw i)

theorem exact_bound (w : I → ℤ)
    (u : I → Sign X) (x : X) (a : I → ℤ) (ha : realizes u x a)
    (small : ∀ i, -1 ≤ a i ∧ a i ≤ 1) :
    table u w x = 2 * energy w a := by
  rw [energy,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← ha i, attained _ (small i)]
  ring

def fibre (ok : (I → ℤ) → Prop) (w : I → ℤ) (u : I → Sign X) (x : X) : Set ℤ :=
  {q | ∃ a : I → ℤ, ok a ∧ realizes u x a ∧ 2 * energy w a = q}

theorem minimum (ok : (I → ℤ) → Prop) (w : I → ℤ) (hw : ∀ i, 0 ≤ w i)
    (u : I → Sign X) (x : X)
    (lift : ∃ a : I → ℤ, ok a ∧ realizes u x a ∧ ∀ i, -1 ≤ a i ∧ a i ≤ 1) :
    IsLeast (fibre ok w u x) (table u w x) := by
  constructor
  · obtain ⟨a, good, rep, h⟩ := lift
    exact ⟨a,good,rep,(exact_bound w u x a rep h).symm⟩
  · rintro _ ⟨a, _, rep, rfl⟩
    exact lower_bound w hw u x a rep

theorem recover_minima {J : Type} [Fintype X] [Fintype J]
    {u : I → Sign X} {v : J → Sign X} {w : I → ℤ} {z : J → ℤ}
    (hu : ∀ i, (u i).active) (hv : ∀ j, (v j).active)
    (su : Function.Injective fun i => (u i).val) (sv : Function.Injective fun j => (v j).val)
    (pw : ∀ i, 0 < w i) (pz : ∀ j, 0 < z j)
    (p : (I → ℤ) → Prop) (q : (J → ℤ) → Prop)
    (a : ∀ x : X, ∃ y : I → ℤ, p y ∧ realizes u x y ∧ ∀ i, -1 ≤ y i ∧ y i ≤ 1)
    (b : ∀ x : X, ∃ y : J → ℤ, q y ∧ realizes v x y ∧ ∀ j, -1 ≤ y j ∧ y j ≤ 1)
    (same : ∀ x : X, ∃ m, IsLeast (fibre p w u x) m ∧ IsLeast (fibre q z v x) m) :
    ∃ e : I ≃ J, ∀ i, (v (e i)).val = (u i).val ∧ z (e i) = w i := by
  apply recover hu hv su sv pw pz
  funext x
  obtain ⟨m, hm, hm'⟩ := same x
  exact ((minimum p w (fun i => (pw i).le) u x (a x)).unique hm).trans
    (hm'.unique (minimum q z (fun i => (pz i).le) v x (b x)))

#print axioms parity_add
#print axioms parity_same
#print axioms lower
#print axioms attained
#print axioms lower_bound
#print axioms exact_bound
#print axioms minimum
#print axioms recover_minima
end Edge180
