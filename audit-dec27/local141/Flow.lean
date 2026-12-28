import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation

/-! Realization of signed vertex demands. For a pair support orient
each edge from the row to the column and negate the column demands. -/

namespace TractableCSP.Local141.Flow
open Finset
variable {V E A : Type} [Fintype E] [Fintype V] [DecidableEq V] [AddCommGroup A]

def step (s t : E → V) (u v : V) := ∃ e, s e = u ∧ t e = v

def charge (u z : V) (w : A) := if u = z then w else 0

def net (s t : E → V) (f : E → A) (z : V) :=
  ∑ e, (charge (s e) z (f e) - charge (t e) z (f e))

omit [Fintype V] in
theorem combine (s t : E → V) (f g : E → A) (z : V) :
    net s t (fun e => f e + g e) z = net s t f z + net s t g z := by
  simp only [net,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hs : s i = z <;> by_cases ht : t i = z <;>
    simp [charge,hs,ht,add_comm]

omit [Fintype V] in
theorem along (s t : E → V) {u v : V} (p : Relation.EqvGen (step s t) u v)
    (w : A) : ∃ f : E → A, ∀ z, net s t f z = charge u z w - charge v z w := by
  classical
  induction p with
  | rel u v edge =>
    obtain ⟨e,rfl,rfl⟩ := edge
    refine ⟨fun i => if i = e then w else 0, fun z => ?_⟩
    rw [net,sum_eq_single_of_mem e (mem_univ e)]
    · simp
    · intro i _ hi
      simp [hi,charge]
  | refl u => exact ⟨fun _ => 0,by simp [net,charge]⟩
  | symm u v _ ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨fun e => -f e,fun z => ?_⟩
    rw [← neg_sub,← hf,net,net,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hs : s i = z <;> by_cases ht : t i = z <;> simp [charge,hs,ht]
  | trans u v r _ _ h k =>
    obtain ⟨f,hf⟩ := h
    obtain ⟨g,hg⟩ := k
    refine ⟨fun e => f e + g e,fun z => ?_⟩
    rw [combine,hf,hg,sub_add_sub_cancel]

theorem total (s t : E → V) (r : V → V) (same : ∀ e, r (s e) = r (t e))
    (w : E → A) (i : V) : ∑ z, (if r z = i then net s t w z else 0) = 0 := by
  have f (u : V) (a : A) :
      ∑ z, (if r z = i then charge u z a else 0) = if r u = i then a else 0 := by
    rw [sum_eq_single_of_mem u (mem_univ u)]
    · simp [charge]
    · intro z _ ne
      simp [charge,Ne.symm ne]
  have sep (z : V) (a b : A) : (if r z = i then a-b else 0) =
      (if r z = i then a else 0) - (if r z = i then b else 0) := by split <;> simp
  simp only [net, ite_sum_zero, sep]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [sum_sub_distrib,f,f,same,sub_self]

theorem realize (s t : E → V) (r : V → V)
    (path : ∀ z, Relation.EqvGen (step s t) z (r z)) (w : V → A)
    (h : ∀ i, ∑ z, (if r z = i then w z else 0) = 0) :
    ∃ f : E → A, ∀ z, net s t f z = w z := by
  choose g hg using fun x => along s t (path x) (w x)
  refine ⟨fun e => ∑ x, g x e, fun z => ?_⟩
  have add (a : V) (u : V → A) : charge a z (∑ x, u x) = ∑ x, charge a z (u x) := by
    by_cases ha : a = z <;> simp [charge,ha]
  have factor : net s t (fun e => ∑ x, g x e) z = ∑ x, net s t (g x) z := by
    simp only [net]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun x e =>
      charge (s e) z (g x e) - charge (t e) z (g x e))]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_sub_distrib,add,add]
  rw [factor]
  simp only [hg,charge,sum_sub_distrib,h z,sub_zero]
  simp

#print axioms combine
#print axioms along
#print axioms total
#print axioms realize
end TractableCSP.Local141.Flow
