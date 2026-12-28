import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

open Finset

namespace Condition
variable {V : Type} [AddCommGroup V] [DecidableEq V]

def Closed (U : Finset V) : Prop := ∀ x ∈ U, ∀ y ∈ U, x - y ∈ U

/-- Every nonempty translated intersection injects into the one at zero. -/
theorem translated {U H : Finset V} (u : Closed U) (h : Closed H) (v : V) :
    #({x ∈ U | x + v ∈ H}) ≤ #({x ∈ U | x ∈ H}) := by
  by_cases hn : ({x ∈ U | x + v ∈ H} : Finset V).Nonempty
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨ua, ha⟩ := mem_filter.mp ha
    refine card_le_card_of_injOn (fun x => x-a) (fun b hb => ?_) (fun b _ c _ eq => sub_left_inj.mp eq)
    obtain ⟨ub, hb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨u b ub a ua, by simpa using h _ hb _ ha⟩
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

variable [Fintype V]

theorem density {U H : Finset V} (u : Closed U) (h : Closed H) :
    #U * #H ≤ Fintype.card V * #({x ∈ U | x ∈ H}) := by
  have count (x : V) : ∑ v : V, (if x+v ∈ H then 1 else 0 : ℕ) = #H := by
    have eq := Equiv.sum_comp (Equiv.addLeft x) (fun w => if w ∈ H then 1 else (0 : ℕ))
    exact eq.trans (by simp [← card_filter])
  calc
    #U * #H = ∑ x ∈ U, ∑ v : V, (if x+v ∈ H then 1 else 0 : ℕ) := by simp [count]
    _ = ∑ v : V, #({x ∈ U | x + v ∈ H}) := by rw [sum_comm]; simp only [card_filter]
    _ ≤ ∑ _v : V, #({x ∈ U | x ∈ H}) := sum_le_sum fun v _ => translated u h v
    _ = _ := by simp

/-- Holding the other columns fixed, the rejected column set is either
empty, the whole space, or a hyperplane. All three are closed here. -/
theorem one {U H : Finset V} (u : Closed U) (h : Closed H) :
    Fintype.card V * (∑ x ∈ U, if x ∈ H then 0 else (1 : ℕ)) ≤
      #U * (∑ x : V, if x ∈ H then 0 else (1 : ℕ)) := by
  have parts (A : Finset V) :
      (∑ x ∈ A, if x ∈ H then 0 else (1 : ℕ)) + #({x ∈ A | x ∈ H}) = #A := by
    rw [card_filter, ← sum_add_distrib]
    have unit (x : V) : (if x ∈ H then 0 else (1 : ℕ)) + (if x ∈ H then 1 else 0) = 1 := by
      split <;> simp
    simp only [unit]
    simp
  have p := parts U
  have t := parts univ
  simp only [filter_mem_eq_inter, univ_inter, card_univ] at t
  have u1 := congrArg (Fintype.card V * ·) p
  have t1 := congrArg (#U * ·) t
  rw [Nat.mul_add] at u1
  rw [Nat.mul_add, Nat.mul_comm #U (Fintype.card V)] at t1
  have := density u h
  omega

def mass : List (Finset V) → (List V → ℕ) → ℕ
  | [], f => f []
  | U :: us, f => ∑ x ∈ U, mass us (fun v => f (x::v))

theorem exchange (us : List (Finset V)) (U : Finset V) (f : V → List V → ℕ) :
    (∑ x ∈ U, mass us (f x)) = mass us (fun l => ∑ x ∈ U, f x l) := by
  induction us generalizing f with
  | nil => rfl
  | cons A xs ih =>
    simp only [mass]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => ih (fun x l => f x (a::l))

theorem compare (us : List (Finset V)) (f g : List V → ℕ) (a b : ℕ)
    (h : ∀ l, a * f l ≤ b * g l) : a * mass us f ≤ b * mass us g := by
  induction us generalizing f g with
  | nil => exact h []
  | cons A xs ih =>
    rw [mass, mass, mul_sum, mul_sum]
    exact sum_le_sum fun x _ => ih _ _ fun l => h (x::l)

def Slices (f : List V → ℕ) : Prop :=
  ∀ l r : List V, ∃ H : Finset V, Closed H ∧ ∀ x, f (l ++ x::r) = if x ∈ H then 0 else 1

/-- Counts of full rank matrices inside an arbitrary product of column
subspaces. Cross multiplication avoids any premise on nonzero measures. -/
theorem product (us : List (Finset V)) (valid : ∀ U ∈ us, Closed U)
    (f : List V → ℕ) (hf : Slices f) :
    (Fintype.card V)^us.length * mass us f ≤
      (us.map card).prod * mass (List.replicate us.length univ) f := by
  induction us generalizing f with
  | nil => simp [mass]
  | cons U us ih =>
    have split : Fintype.card V * mass (U::us) f ≤ #U * mass (univ :: us) f := by
      simp only [mass, exchange us U (fun x l => f (x::l)), exchange us univ (fun x l => f (x::l))]
      apply compare
      intro l
      obtain ⟨H,hH,e⟩ := hf [] l
      simp only [List.nil_append] at e
      simp only [e]
      exact one (valid U (by simp)) hH
    have tail : ∀ x : V, Slices (fun l => f (x::l)) := fun x l r => hf (x::l) r
    have bound := sum_le_sum (s := (univ : Finset V)) fun x _ =>
      ih (fun B hb => valid B (by simp [hb])) _ (tail x)
    rw [← mul_sum, ← mul_sum] at bound
    simp only [List.length_cons, List.map_cons, List.prod_cons, List.replicate_succ, pow_succ]
    rw [mul_assoc, mul_assoc #U]
    refine le_trans (Nat.mul_le_mul_left _ split) ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ bound

section Rank
open Submodule
variable (K : Type) [Field K] [Module K V]
open scoped Classical in
noncomputable def full (l : List V) : ℕ :=
  if span K {x | x ∈ l} = ⊤ then 1 else 0

theorem rejected (S : Set V) (x y : V)
    (hx : span K (insert x S) ≠ ⊤) (hy : span K (insert y S) ≠ ⊤) :
    span K (insert (x-y) S) ≠ ⊤ := by
  intro all
  have obs (a : V) (bad : span K (insert a S) ≠ ⊤) (h : x-y ∈ span K (insert a S)) : False := by
    apply bad
    apply top_unique
    rw [← all]
    apply span_le.mpr
    exact Set.insert_subset_iff.mpr ⟨h,fun z hz => subset_span (Set.mem_insert_of_mem a hz)⟩
  have mem : x ∈ span K (insert (x-y) S) := by rw [all]; trivial
  obtain ⟨a,z,hz,eq⟩ := mem_span_insert.mp mem
  have incl (b : V) : span K S ≤ span K (insert b S) :=
    span_mono (Set.subset_insert b S)
  have ins (b : V) : b ∈ span K (insert b S) := subset_span (Set.mem_insert b S)
  by_cases ha : a = 0
  · rw [ha, zero_smul, zero_add] at eq
    exact obs y hy ((span K (insert y S)).sub_mem (eq.symm ▸ incl y hz) (ins y))
  · apply obs x hx
    rw [← (span K (insert x S)).smul_mem_iff ha, eq_sub_of_add_eq eq.symm]
    exact (span K (insert x S)).sub_mem (ins x) (incl x hz)

theorem rank_slices : Slices (full (V := V) K) := by
  classical
  intro l r
  let S : Set V := {v | v ∈ l ++ r}
  let H := (univ : Finset V).filter fun v => span K (insert v S) ≠ ⊤
  have mem (v : V) : v ∈ H ↔ span K (insert v S) ≠ ⊤ := by simp [H]
  refine ⟨H, fun x hx y hy => (mem _).mpr (rejected K S x y ((mem _).mp hx) ((mem _).mp hy)), ?_⟩
  intro x
  have e : {v | v ∈ l ++ x::r} = insert x S := by
    ext v
    simp [S, or_left_comm, or_assoc]
  unfold full
  simp only [e, mem]
  by_cases a : span K (insert x S) = ⊤ <;> simp [a]

theorem count_full (us : List (Finset V)) (closed : ∀ U ∈ us, Closed U) :
    (Fintype.card V)^us.length * mass us (full K) ≤
      (us.map card).prod * mass (List.replicate us.length (univ : Finset V)) (full K) :=
  product us closed _ (rank_slices K)

end Rank

theorem cutoff : (16385:ℕ)^145 < 2^2040 ∧ 2^2040 ≤ (16385:ℕ)^146 := by decide +kernel
theorem tail : (916:ℕ)^240 < 100^240 * 2^768 := by decide +kernel

#print axioms translated
#print axioms density
#print axioms one
#print axioms exchange
#print axioms compare
#print axioms product
#print axioms rejected
#print axioms rank_slices
#print axioms count_full
#print axioms cutoff
#print axioms tail
end Condition
