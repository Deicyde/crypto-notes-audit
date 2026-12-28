import Recover
import Balance

/-! Use the balanced orientation lemma on the bipartite support of a parity
matrix. This supplies the small representatives needed for graph recovery. -/
namespace MappingClasses.Hardness.Audit180
open Finset Sum Edge180
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup X]

def pair (e : ι × ι) : (ι ⊕ ι) × (ι ⊕ ι) := (inl e.1, inr e.2)
def spike (e : ι × ι) (d : ℤ) : ι × ι → ℤ := fun f => if f = e then d else 0

theorem neck_add (a b : ι × ι → ℤ) (v : ι ⊕ ι) :
    onNeck rowOrColumn (a+b) v = onNeck rowOrColumn a v + onNeck rowOrColumn b v := by
  cases v <;> simp [row,col,sum_add_distrib,add_comm]

theorem spike_value (e : ι × ι) (s : Bool) (v : ι ⊕ ι) :
    onNeck rowOrColumn (spike e (Balance.sgn s)) v = Balance.amount v (pair e,s) := by
  rcases e with ⟨i,j⟩
  cases v with
  | inl k =>
    by_cases h : k = i
    · subst k; simp [row, spike, Balance.amount, Balance.hit, pair]
    · simp [row, spike, Balance.amount, Balance.hit, pair, h]
  | inr k =>
    by_cases h : k = j
    · subst k; simp [col, spike, Balance.amount, Balance.hit, pair]
    · simp [col, spike, Balance.amount, Balance.hit, pair, h]

theorem from_list (es : List (ι × ι)) (nd : es.Nodup)
    (s : List (Balance.Marked (ι ⊕ ι))) (proj : s.map Prod.fst = es.map pair) :
    ∃ a : ι × ι → ℤ, (∀ e, if e ∈ es then (a e = 1 ∨ a e = -1) else a e = 0) ∧
      ∀ v, onNeck rowOrColumn a v = Balance.net v s := by
  induction es generalizing s with
  | nil =>
    simp only [List.map_nil,List.map_eq_nil_iff] at proj
    subst s
    exact ⟨0, by simp, by intro v; cases v <;> simp [row,col,Balance.net]⟩
  | cons e es ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨⟨g,b⟩,t,rfl,hg,ht⟩ := List.map_eq_cons_iff.mp proj
    change g = pair e at hg
    subst g
    obtain ⟨a,ha,net⟩ := ih nd t ht
    refine ⟨spike e (Balance.sgn b) + a, ?_, fun v => ?_⟩
    · intro f
      by_cases h : f = e
      · subst f
        have zero := ha e
        rw [ite_eq_right out] at zero
        simpa [spike,zero] using Balance.unit b
      · simpa [h,spike] using ha f
    · rw [neck_add, spike_value, net, Balance.net]

theorem same_neck (a b : ι × ι → ℤ) (h : ∀ e, parity (a e) = parity (b e)) (v : ι ⊕ ι) :
    parity (onNeck rowOrColumn a v) = parity (onNeck rowOrColumn b v) := by
  choose c hc using fun e => (parity_same _ _).mp (h e)
  have eq : a = b + (c+c) := by
    ext e
    simp only [Pi.add_apply]
    have := hc e
    omega
  apply (parity_same _ _).mpr
  refine ⟨onNeck rowOrColumn c v, ?_⟩
  rw [eq,neck_add,neck_add]
  omega

theorem lift (a : ι × ι → ℤ) :
    ∃ b : ι × ι → ℤ, (∀ f, parity (measure b f) = parity (measure a f)) ∧
      ∀ f, -1 ≤ measure b f ∧ measure b f ≤ 1 := by
  let S := univ.filter fun e => a e % 2 ≠ 0
  obtain ⟨s,hs,bd⟩ := Balance.bounded_signing (S.toList.map pair)
  obtain ⟨b,supp,net⟩ := from_list S.toList S.nodup_toList s hs
  have ctrl (e) : parity (b e) = parity (a e) ∧ -1 ≤ b e ∧ b e ≤ 1 := by
    have h := supp e
    simp only [mem_toList, S, mem_filter, mem_univ, true_and] at h
    unfold parity
    split_ifs at * <;> omega
  refine ⟨b,?_,?_⟩
  · rintro (v|e)
    · exact same_neck b a (fun f => (ctrl f).1) v
    · exact (ctrl e).1
  · rintro (v|e)
    · simpa only [measure, elim_inl,net] using bd v
    · exact (ctrl e).2

def Parameterizes (u : Features ι → Sign X) :=
  (∀ a, ∃ x, realizes u x (measure a)) ∧ ∀ x, ∃ a, realizes u x (measure a)

theorem small {u : Features ι → Sign X} (p : Parameterizes u) : Complete u := by
  refine ⟨p.1,fun x => ?_⟩
  obtain ⟨a,ha⟩ := p.2 x
  obtain ⟨b,e,hb⟩ := lift a
  exact ⟨b,fun i => (e i).trans (ha i),hb⟩

theorem of_minima [Fintype X] {n : ℕ} (two : 2 ≤ n)
    {G H : GraphCode} (lg : G.1 ≤ n) (lh : H.1 ≤ n)
    {u v : Features (Fin n) → Sign X} (hu : Parameterizes u) (hv : Parameterizes v)
    (same : ∀ x : X, ∃ m, IsLeast (values (graphMatrix G n) u x) m ∧
      IsLeast (values (graphMatrix H n) v x) m) : Isomorphic G H :=
  recover_graph two lg lh (small hu) (small hv) same

#print axioms neck_add
#print axioms spike_value
#print axioms from_list
#print axioms same_neck
#print axioms lift
#print axioms small
#print axioms of_minima
end MappingClasses.Hardness.Audit180
