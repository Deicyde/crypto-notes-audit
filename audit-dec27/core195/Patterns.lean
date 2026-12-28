import Local
import Mathlib.Data.Finset.Image

/-! Sparse recording in an arbitrary group, using the right action from Local.
The label B records precisely the positive edges whose source is in both
S and B. Traversing such an edge backwards contributes its inverse. -/
namespace Core195.Patterns
open FreeGroup

variable {I Q P : Type} [Group Q] [DecidableEq Q] [Group P]
variable (π : FreeGroup I →* Q) (ρ : FreeGroup I →* P) (S : Finset Q)

def weight (i : I) (x : Q) (B : Finset Q) : P :=
  if x ∈ S ∧ x ∈ B then ρ (of i) else 1

def move (i : I) : Equiv.Perm (Q × (Finset Q → P)) where
  toFun p := (p.1 * π (of i), fun B => p.2 B * weight ρ S i p.1 B)
  invFun p := (p.1 * (π (of i))⁻¹, fun B =>
    p.2 B * (weight ρ S i (p.1 * (π (of i))⁻¹) B)⁻¹)
  left_inv := by rintro ⟨x,c⟩; simp
  right_inv := by rintro ⟨x,c⟩; simp

def action : FreeGroup I →* Equiv.Perm (Q × (Finset Q → P)) :=
  FreeGroup.lift fun i => (move π ρ S i)⁻¹

theorem forward (i : I) (x : Q) (c : Finset Q → P) :
    right (action π ρ S) (of i) (x,c) =
      (x * π (of i), fun B => c B * weight ρ S i x B) := by
  unfold right action
  rw [_root_.map_inv, lift_apply_of, inv_inv]
  rfl

theorem backward (i : I) (x : Q) (c : Finset Q → P) :
    right (action π ρ S) (of i)⁻¹ (x,c) =
      (x * (π (of i))⁻¹, fun B => c B * (weight ρ S i (x * (π (of i))⁻¹) B)⁻¹) := by
  unfold right action
  rw [inv_inv, lift_apply_of]
  rfl

theorem base (w : FreeGroup I) : ∀ p : Q × (Finset Q → P),
    (right (action π ρ S) w p).1 = p.1 * π w := by
  induction w using FreeGroup.induction_on with
  | one => simp [right]
  | of i => rintro ⟨x,c⟩; rw [forward]
  | inv_of i _ => rintro ⟨x,c⟩; rw [backward, _root_.map_inv]
  | mul g h hg hh => intro p; rw [step, hh, hg, _root_.map_mul, mul_assoc]

/-- Compare the B coordinate of a walk on S with the T coordinate of a
walk on T. The base points differ by left translation and the products
by a fixed left factor. Neither Q nor P has to be commutative. -/
def aligned (z : Q) (B T : Finset Q) (d : P) (p q : Q × (Finset Q → P)) : Prop :=
  p.1 = z * q.1 ∧ p.2 B = d * q.2 T

theorem preserve (z : Q) (B T : Finset Q)
    (same : ∀ x : Q, (z*x ∈ S ∧ z*x ∈ B) ↔ x ∈ T)
    (d : P) (w : FreeGroup I) : ∀ p q, aligned z B T d p q →
      aligned z B T d (right (action π ρ S) w p) (right (action π ρ T) w q) := by
  induction w using FreeGroup.induction_on with
  | one => simp [right]
  | of i =>
    rintro ⟨y,c⟩ ⟨x,e⟩ ⟨hy,hc⟩
    change y = z * x at hy
    change c B = d * e T at hc
    rw [forward,forward]
    simp only [aligned, hy, hc, mul_assoc, weight, same, and_self]
  | inv_of i _ =>
    rintro ⟨y,c⟩ ⟨x,e⟩ ⟨hy,hc⟩
    change y = z * x at hy
    change c B = d * e T at hc
    rw [backward,backward]
    simp only [aligned, hy, hc, mul_assoc, weight, same, and_self]
  | mul g h hg hh =>
    intro p q hpq
    rw [step,step]
    exact hh _ _ (hg _ _ hpq)

/-- The product read by the T coordinate with origin x and unit initial value. -/
def selected (T : Finset Q) (w : FreeGroup I) (x : Q) : P :=
  (right (action π ρ T) w (x, fun _ => 1)).2 T

theorem coordinate (z : Q) (B T : Finset Q)
    (same : ∀ x : Q, (z*x ∈ S ∧ z*x ∈ B) ↔ x ∈ T)
    (w : FreeGroup I) (x : Q) (c : Finset Q → P) :
    (right (action π ρ S) w (z*x,c)).2 B = c B * selected π ρ T w x :=
  (preserve π ρ S z B T same (c B) w (z*x,c) (x, fun _ => 1)
    ⟨rfl, (mul_one _).symm⟩).2

theorem selected_mul (T : Finset Q) (g h : FreeGroup I) (x : Q) :
    selected π ρ T (g*h) x = selected π ρ T g x * selected π ρ T h (x * π g) := by
  have read := coordinate π ρ T 1 T T (by simp) h (x * π g)
    (right (action π ρ T) g (x, fun _ => 1)).2
  rw [one_mul, ← base π ρ T g (x, fun _ => 1)] at read
  unfold selected at *
  rw [step, ← base π ρ T g (x, fun _ => 1)]
  exact read

def shift (z : Q) (T : Finset Q) : Finset Q := T.image (z * ·)

theorem mem_shift (z x : Q) (T : Finset Q) : z*x ∈ shift z T ↔ x ∈ T := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
    exact (mul_left_cancel e : a = x) ▸ ha
  · exact Finset.mem_image_of_mem (z * ·)

theorem translate (z : Q) (T : Finset Q) (w : FreeGroup I) (x : Q) :
    selected π ρ (shift z T) w (z*x) = selected π ρ T w x := by
  have read := coordinate π ρ (shift z T) z (shift z T) T
    (fun a => by simp [mem_shift]) w x (fun _ => 1)
  exact read.trans (one_mul _)

def covers (r : ℕ) : Prop :=
  ∀ T : Finset Q, T.card ≤ r → ∃ z : Q, shift z T ⊆ S

theorem vanishes (r : ℕ) (rich : covers S r) (w : FreeGroup I)
    (fixed : ∀ z : Q, ∃ c : Finset Q → P, right (action π ρ S) w (z,c) = (z,c))
    (T : Finset Q) (small : T.card ≤ r) : selected π ρ T w 1 = 1 := by
  obtain ⟨z,hz⟩ := rich T small
  have same : ∀ x, (z*x ∈ S ∧ z*x ∈ shift z T) ↔ x ∈ T := by
    intro x
    exact ⟨fun h => (mem_shift z x T).mp h.2,
      fun h => ⟨hz ((mem_shift z x T).mpr h), (mem_shift z x T).mpr h⟩⟩
  obtain ⟨c,hc⟩ := fixed z
  have read := coordinate π ρ S z (shift z T) T same w 1 c
  rw [mul_one,hc] at read
  exact mul_left_cancel (read.symm.trans (mul_one _).symm)

theorem core (onto : Function.Surjective π) (r : ℕ) (rich : covers S r)
    (w : FreeGroup I) (c : Finset Q → P)
    (hw : w ∈ (fix (action π ρ S) (1,c)).normalCore)
    (T : Finset Q) (small : T.card ≤ r) : selected π ρ T w 1 = 1 := by
  refine vanishes π ρ S r rich w ?_ T small
  intro z
  obtain ⟨t,ht⟩ := onto z
  have root : right (action π ρ S) (t*w*t⁻¹) (1,c) = (1,c) := hw t
  have loop := congrArg (right (action π ρ S) t) root
  rw [← step, mul_assoc (t*w), inv_mul_cancel, mul_one, step] at loop
  have loc : (right (action π ρ S) t (1,c)).1 = z := by rw [base,ht]; exact one_mul _
  refine ⟨(right (action π ρ S) t (1,c)).2, ?_⟩
  rw [← loc]
  exact loop

#print axioms forward
#print axioms backward
#print axioms base
#print axioms preserve
#print axioms coordinate
#print axioms selected_mul
#print axioms mem_shift
#print axioms translate
#print axioms vanishes
#print axioms core

end Core195.Patterns
