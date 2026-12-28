import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Fin.Tuple.Basic

/- A product is covered by d+1 subsets. In each subset the corresponding
   coordinate has countably many possibilities when the others are fixed. -/
noncomputable section
namespace Audit206
open Cardinal Function Set

theorem union_size {d : ℕ} {c : Cardinal} (large : ℵ₀ ≤ c) {X Y : Type} (size : #Y = c)
    (g : (Fin (d+1) → Y) → Set X) (small : ∀ f, (g f).Countable) :
    #(⋃ f, g f) ≤ c := by
  have eq : #(Fin (d+1) → Y) = c := by
    rw [mk_arrow, lift_id, lift_id, size, mk_fin, power_natCast, power_nat_eq large (Nat.succ_pos d)]
  refine (mk_iUnion_le g).trans ?_
  rw [eq]
  refine (mul_le_mul le_rfl ?_ zero_le zero_le).trans_eq (mul_eq_self large)
  exact ciSup_le' fun f => (le_aleph0_iff_set_countable.mpr (small f)).trans large

theorem grid (d : ℕ) {X : Type} (A : Fin (d+1) → (Fin (d+1) → X) → Prop)
    (cover : ∀ x, ∃ i, A i x)
    (thin : ∀ i x, Set.Countable {a | A i (update x i a)}) :
    #X ≤ ℵ_ (d : Ordinal) := by
  induction d generalizing X with
  | zero =>
    rw [Nat.cast_zero, aleph_zero, mk_le_aleph0_iff]
    by_cases h : Nonempty X
    · obtain ⟨u⟩ := h
      rw [← Set.countable_univ_iff]
      refine (thin 0 (fun _ => u)).mono ?_
      intro a _
      obtain ⟨i,hi⟩ := cover (update (fun _ => u) 0 a)
      have eq : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst i
      exact hi
    · have := not_nonempty_iff.mp h
      infer_instance
  | succ d ih =>
    by_contra! large
    rw [Nat.cast_add_one, ← succ_aleph] at large
    obtain ⟨Y, size⟩ := le_mk_iff_exists_set.mp large.le
    let f (x : Fin (d+1) → Y) : Fin (d+1) → X := Subtype.val ∘ x
    let g (x : Fin (d+1) → Y) := {a : X | A 0 (Fin.cons a (f x))}
    have small (x) : (g x).Countable := by
      have p := thin 0 (Fin.cons (f x 0) (f x))
      simpa only [Fin.update_cons_zero] using p
    have bound := union_size ((aleph0_le_aleph _).trans (Order.le_succ _)) size g small
    have outside : ∃ b : X, b ∉ ⋃ x, g x := by
      by_contra! hin
      have top : (⋃ x, g x) = Set.univ := eq_univ_of_forall hin
      rw [top, mk_univ] at bound
      exact large.not_ge bound
    obtain ⟨b,hb⟩ := outside
    let B (i : Fin (d+1)) (x : Fin (d+1) → Y) := A i.succ (Fin.cons b (f x))
    have full (x) : ∃ i, B i x := by
      obtain ⟨i,hi⟩ := cover (Fin.cons b (f x))
      cases i using Fin.cases with
      | zero => exact (hb (mem_iUnion.mpr ⟨x,hi⟩)).elim
      | succ i => exact ⟨i,hi⟩
    have line (i x) : Set.Countable {a | B i (update x i a)} := by
      have p := (thin i.succ (Fin.cons b (f x))).preimage (Subtype.val_injective (p := Y))
      refine p.mono fun a ha => ?_
      change A i.succ (Fin.cons b (Subtype.val ∘ update x i a)) at ha
      rw [comp_update, Fin.cons_update] at ha
      exact ha
    have impossible := ih B full line
    rw [size] at impossible
    exact (Order.lt_succ _).not_ge impossible

#print axioms union_size
#print axioms grid
end Audit206
