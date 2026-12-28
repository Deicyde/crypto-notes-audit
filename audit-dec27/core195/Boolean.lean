import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Recovering a product of upper unitriangular matrices from products
selected by small sets of colors. Repetitions and order both matter. -/

namespace Core195
open Finset
variable {Q R : Type} [DecidableEq Q] [Ring R]

/-- A sum of weighted Boolean monomials, each using at most d colors. -/
inductive Fits (d : ℕ) : (Finset Q → R) → Prop
  | atom (s : Finset Q) (a : R) (h : s.card ≤ d) :
      Fits d (fun t => if s ⊆ t then a else 0)
  | add {f g : Finset Q → R} (hf : Fits d f) (hg : Fits d g) :
      Fits d (fun t => f t + g t)

variable {d e : ℕ} {f : Finset Q → R}

theorem Fits.const (a : R) : Fits d (fun _ : Finset Q => a) := by
  simpa using (Fits.atom (Q := Q) (d := d) ∅ a (by simp))

theorem Fits.mono (hf : Fits d f) (de : d ≤ e) : Fits e f := by
  induction hf with
  | atom s a h => exact .atom s a (h.trans de)
  | add _ _ i j => exact .add i j

theorem Fits.mask (hf : Fits d f) (x : Q) (b : R) :
    Fits (d+1) (fun t => if x ∈ t then b * f t else 0) := by
  induction hf with
  | atom s a h =>
    have e : (fun t => if x ∈ t then b * (if s ⊆ t then a else 0) else 0) =
        (fun t => if insert x s ⊆ t then b * a else 0) := by
      funext t
      by_cases u : x ∈ t <;> by_cases v : s ⊆ t <;> simp [insert_subset_iff, u, v]
    rw [e]
    exact .atom _ _ ((card_insert_le _ _).trans (Nat.add_le_add_right h 1))
  | add hf hg i j =>
    convert Fits.add i j using 1
    funext t
    by_cases u : x ∈ t <;> simp [u, mul_add]

theorem Fits.diff (hf : Fits (d+1) f) (x : Q) :
    Fits d (fun t => f (insert x t) - f (t.erase x)) := by
  induction hf with
  | atom s a h =>
    by_cases u : x ∈ s
    · have e : (fun t => (if s ⊆ insert x t then a else 0) -
          (if s ⊆ t.erase x then a else 0)) =
          (fun t => if s.erase x ⊆ t then a else 0) := by
        funext t
        have h1 : s ⊆ insert x t ↔ s.erase x ⊆ t := by
          constructor
          · intro hs y hy
            exact (mem_insert.mp (hs (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
          · intro hs y hy
            by_cases yx : y = x
            · exact mem_insert.mpr (.inl yx)
            · exact mem_insert.mpr (.inr (hs (mem_erase.mpr ⟨yx,hy⟩)))
        have h2 : ¬ s ⊆ t.erase x := fun hs => (mem_erase.mp (hs u)).1 rfl
        simp [h1,h2]
      rw [e]
      exact .atom _ _ (by rw [card_erase_of_mem u]; omega)
    · have e : (fun t => (if s ⊆ insert x t then a else 0) -
          (if s ⊆ t.erase x then a else 0)) = (fun _ : Finset Q => (0 : R)) := by
        funext t
        have h1 : s ⊆ insert x t ↔ s ⊆ t.erase x := by
          constructor
          · intro hs y hy
            have yx : y ≠ x := by rintro rfl; exact u hy
            exact mem_erase.mpr ⟨yx, (mem_insert.mp (hs hy)).resolve_left yx⟩
          · intro hs y hy
            exact mem_insert.mpr (.inr (mem_erase.mp (hs hy)).2)
        simp [h1]
      rw [e]
      exact .const _
  | add hf hg i j =>
    convert Fits.add i j using 1
    funext t
    exact add_sub_add_comm _ _ _ _

theorem Fits.recover (hf : Fits d f) (h : ∀ s, s.card ≤ d → f s = 0) (t : Finset Q) :
    f t = 0 := by
  induction d generalizing f t with
  | zero =>
    have hc : f t = f ∅ := by
      clear h
      induction hf with
      | atom s a hs =>
        have : s = ∅ := card_eq_zero.mp (by omega)
        simp [this]
      | add _ _ i j => exact congrArg₂ (· + ·) i j
    exact hc.trans (h _ (by simp))
  | succ d ih =>
    induction t using Finset.induction_on with
    | empty => exact h _ (by simp)
    | @insert x t xt it =>
      have e := ih (hf.diff x) (by
        intro s hs
        rw [h _ ((card_insert_le x s).trans (Nat.add_le_add_right hs 1)),
          h _ ((card_erase_le ..).trans (by omega)),sub_zero]) t
      simpa [erase_eq_of_notMem xt,it] using e


theorem Fits.sum {ι : Type} (s : Finset ι) (g : ι → Finset Q → R) (hg : ∀ k, Fits d (g k)) :
    Fits d (fun t => ∑ k ∈ s, g k t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Fits.const (d := d) (Q := Q) (0 : R))
  | @insert k s hk ih =>
    simp only [sum_insert hk]
    exact .add (hg k) ih

variable {r : ℕ} {P : Type} [Group P]
abbrev Mat (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R

def selected : List (Q × P) → Finset Q → P
  | [], _ => 1
  | (x,a) :: w, t => (if x ∈ t then a else 1) * selected w t

variable (ρ : P →* Mat r R)
  (tri : ∀ a i k, k ≤ i → (ρ a - 1) i k = 0)
include tri

theorem entry (w : List (Q × P)) (i j : Fin r) :
    Fits (r - 1 - i.val) (fun t => ρ (selected w t) i j) := by
  induction w generalizing i with
  | nil => simp only [selected]; exact .const _
  | cons b w ih =>
    obtain ⟨x,a⟩ := b
    let g (k : Fin r) (t : Finset Q) : R :=
      if x ∈ t then (ρ a - 1) i k * ρ (selected w t) k j else 0
    have gfit : ∀ k, Fits (r - 1 - i.val) (g k) := by
      intro k
      by_cases h : k ≤ i
      · simp only [g,tri a i k h, zero_mul, ite_self]
        exact .const _
      · exact ((ih k).mask x ((ρ a - 1) i k)).mono (by omega)
    have h := Fits.add (ih i) (Fits.sum univ g gfit)
    convert h using 1
    funext t
    by_cases u : x ∈ t
    · simp only [g, selected, u, ite_true, map_mul]
      have hh : ρ a * ρ (selected w t) =
          ρ (selected w t) + (ρ a - 1) * ρ (selected w t) := by
        rw [sub_mul,one_mul,add_sub_cancel]
      rw [hh, Matrix.add_apply]
      rfl
    · simp [g, selected, u]

/-- Testing only sets of size strictly less than the representation dimension
suffices, even for noncommuting group elements and arbitrarily long lists. -/
theorem recover_product (faithful : Function.Injective ρ) (w : List (Q × P))
    (small : ∀ s, s.card < r → selected w s = 1) (t : Finset Q) :
    selected w t = 1 := by
  apply faithful
  ext i j
  have h := (entry ρ tri w i j).add (Fits.const (-(ρ 1 i j)))
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact h.recover (fun s hs => by rw [small s (by omega),add_neg_cancel]) t

#print axioms Fits.const
#print axioms Fits.mono
#print axioms Fits.mask
#print axioms Fits.diff
#print axioms Fits.recover
#print axioms Fits.sum
#print axioms entry
#print axioms recover_product
end Core195
