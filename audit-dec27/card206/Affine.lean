import Blocks
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/- Construct small covering designs on repeated points of a finite affine
   space. A pair (normal, offset) encodes a hyperplane, with scalar copies. -/
noncomputable section
namespace Audit206.Affine
open Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {q n b : ℕ}

def dot (v x : Fin q → F) := ∑ i, v i * x i

def forms (F : Type) [Field F] [Fintype F] (q : ℕ) :=
  ((univ : Finset (Fin q → F)).erase 0) ×ˢ (univ : Finset F)

def block (U : Finset (Fin n)) (L : Fin n → (Fin q → F) × Fin b)
    (p : (Fin q → F) × F) := U.filter fun i => dot p.1 (L i).1 = p.2

theorem valid {p : (Fin q → F) × F} : p ∈ forms F q ↔ p.1 ≠ 0 := by simp [forms]

theorem count (F : Type) [Field F] [Fintype F] (q : ℕ) :
    (forms F q).card = (Fintype.card F ^ q - 1) * Fintype.card F := by
  simp [forms,card_erase_of_mem]

theorem through (L : Fin n → (Fin q → F) × Fin b) {σ U : Finset (Fin n)}
    (pos : 0 < q) (inside : σ ⊆ U) (few : σ.card ≤ q) :
    ∃ p ∈ forms F q, σ ⊆ block U L p := by
  rcases σ.eq_empty_or_nonempty with rfl|ne
  · refine ⟨(fun _ => 1,0),valid.mpr ?_,empty_subset _⟩
    exact fun eq => one_ne_zero (congrFun eq ⟨0,pos⟩)
  let f (p : (Fin q → F) × F) (i : ↥σ) := dot p.1 (L i).1 - p.2
  have notinj : ¬Function.Injective f := by
    intro inj
    have bound := Fintype.card_le_of_injective f inj
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,
      Fintype.card_coe,← pow_succ] at bound
    exact (Nat.pow_lt_pow_right Fintype.one_lt_card (Nat.lt_succ_of_le few)).not_ge bound
  unfold Function.Injective at notinj
  push Not at notinj
  obtain ⟨p,r,same,diff⟩ := notinj
  have nz : p.1 - r.1 ≠ 0 := by
    intro eq
    have equal := sub_eq_zero.mp eq
    obtain ⟨i,hi⟩ := ne
    have rel : dot p.1 (L i).1 - p.2 = dot r.1 (L i).1 - r.2 := congrFun same ⟨i,hi⟩
    rw [equal] at rel
    exact diff (Prod.ext equal (sub_right_inj.mp rel))
  refine ⟨(p.1-r.1,p.2-r.2),valid.mpr nz,fun i hi => mem_filter.mpr ⟨inside hi,?_⟩⟩
  have rel : dot p.1 (L i).1 - p.2 = dot r.1 (L i).1 - r.2 := congrFun same ⟨i,hi⟩
  change dot (p.1-r.1) (L i).1 = p.2-r.2
  simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [sub_eq_sub_iff_add_eq_add] at rel ⊢
  exact rel.trans (add_comm ..)

theorem multiplicity (U : Finset (Fin n)) (L : Fin n → (Fin q → F) × Fin b) :
    (Fintype.card F - 1) * ((forms F q).image (block U L)).card ≤
      (Fintype.card F ^ q - 1) * Fintype.card F := by
  rw [← count]
  apply mul_card_image_le_card
  intro S hS
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hS
  have some : ∃ i, p.1 i ≠ 0 := by
    by_contra! all
    exact (valid.mp hp) (funext all)
  obtain ⟨i,hi⟩ := some
  let g (t : F) := (fun j => t * p.1 j,t * p.2)
  have h (t : F) (ht : t ≠ 0) : block U L (g t) = block U L p := by
    ext j
    unfold block
    rw [mem_filter,mem_filter]
    simp only [g,dot,mul_assoc,← mul_sum]
    exact and_congr_right' (mul_right_inj' ht)
  have card : ((univ : Finset F).erase 0).card = Fintype.card F - 1 := by simp
  rw [← card]
  apply card_le_card_of_injOn g
  · intro t ht
    have nz := (mem_erase.mp ht).1
    exact mem_filter.mpr ⟨valid.mpr fun eq => mul_ne_zero nz hi (congrFun eq i),h t nz⟩
  · intro t _ s _ eq
    exact mul_right_cancel₀ hi (congrFun (congrArg Prod.fst eq) i)

theorem capacity (U : Finset (Fin n)) (L : Fin n → (Fin q → F) × Fin b)
    (inj : Set.InjOn L ↑U) {p : (Fin q → F) × F} (hp : p ∈ forms F q) :
    Fintype.card F * (block U L p).card ≤ Fintype.card F ^ q * b := by
  have some : ∃ i, p.1 i ≠ 0 := by
    by_contra! all
    exact (valid.mp hp) (funext all)
  obtain ⟨i,hi⟩ := some
  let S := block U L p
  let g (u : F × ↥S) := ((L u.2).1 + Pi.single i u.1,(L u.2).2)
  have score (u : F × ↥S) : dot p.1 (g u).1 = p.2 + p.1 i * u.1 := by
    have h : dot p.1 (L u.2).1 = p.2 := (mem_filter.mp u.2.property).2
    rw [← h]
    simp [dot,g,mul_add,sum_add_distrib,Pi.single_apply]
  have distinct : Function.Injective g := by
    intro u v eq
    have same : u.1 = v.1 := by
      have := congrArg (fun y => dot p.1 y.1) eq
      exact mul_left_cancel₀ hi (add_left_cancel ((score u).symm.trans (this.trans (score v))))
    have snd := congrArg Prod.snd eq
    refine Prod.ext same (Subtype.ext (inj (mem_filter.mp u.2.property).1
      (mem_filter.mp v.2.property).1 (Prod.ext ?_ snd)))
    have fst : (L u.2).1 + Pi.single i u.1 = (L v.2).1 + Pi.single i v.1 := congrArg Prod.fst eq
    rw [same] at fst
    exact add_right_cancel fst
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
    using Fintype.card_le_of_injective g distinct

#print axioms valid
#print axioms count
#print axioms through
#print axioms multiplicity
#print axioms capacity
end Audit206.Affine
