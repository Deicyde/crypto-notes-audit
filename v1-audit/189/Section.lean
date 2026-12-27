import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/- A uniform section on a perfect factor in a mitosis.
   The convention here is x^a = a⁻¹ x a, as in Note 189. -/
namespace UniformSection
open Subgroup
open scoped commutatorElement

variable {L Q U : Type} [Group L] [Group Q] [Group U]

def act (a x : L) := a⁻¹ * x * a
def delta (a b x : L) := act b x * (act a x)⁻¹

lemma act_mul (a x y : L) : act a (x * y) = act a x * act a y := by
  simp [act, mul_assoc]

lemma act_fixed {x : L} (a : L) (h : Commute x a) : act a x = x := by
  rw [act, mul_assoc, h.eq, inv_mul_cancel_left]

variable {π : L →* Q}

lemma cent {z : L} (h : z ∈ center L) (b : L) : Commute z b := (mem_center_iff.mp h b).symm

lemma same (central : π.ker ≤ center L) (a b : L) {x y : L} (same : π x = π y) :
    delta a b x = delta a b y := by
  let z := y⁻¹ * x
  have h : z ∈ center L := central (by simp [z, same])
  have ez : x = y * z := by simp [z]
  rw [ez, delta, act_mul b y z, act_mul a y z, act_fixed b (cent h b),
      act_fixed a (cent h a), delta]
  group

lemma delta_mul (a b x y : L) (h : Commute (act a x) (delta a b y)) :
    delta a b (x * y) = delta a b x * delta a b y := by
  calc
    _ = act b x * delta a b y * (act a x)⁻¹ := by rw [delta, act_mul, act_mul, delta]; group
    _ = _ := by rw [mul_assoc, ← h.inv_left.eq, ← mul_assoc]; rfl

variable [Group.IsPerfect U]

/-- Lifts of the left factor commute with lifts of the right factor. -/
lemma cross (central : π.ker ≤ center L) (i : U →* Q) (u : U → L)
    (hu : ∀ x, π (u x) = i x) (r : L) (h : ∀ x, Commute (i x) (π r)) :
    ∀ x, Commute (u x) r := by
  have hz (x) : delta 1 r (u x) ∈ center L := by
    apply central
    rw [MonoidHom.mem_ker, delta, map_mul, map_inv]
    have a : π (act r (u x)) = i x := by simpa [act, hu] using act_fixed (π r) (h x)
    simp [a, show act 1 (u x) = u x by simp [act], hu]
  let f : U →* L := .mk' (fun x => delta 1 r (u x)) fun x y =>
    (same central 1 r (show π (u (x*y)) = π (u x * u y) by simp [hu])).trans
      (delta_mul _ _ _ _ (cent (hz y) _).symm)
  have trivial : commutator U ≤ f.ker := by
    apply commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (cent (hz x) _).eq
  intro x
  have e : delta 1 r (u x) = 1 := MonoidHom.mem_ker.mp (trivial Group.IsPerfect.mem_commutator)
  rw [delta, mul_inv_eq_one, show act 1 (u x) = u x by simp [act]] at e
  rw [act, mul_assoc, inv_mul_eq_iff_eq_mul] at e
  exact e

/-- The section is given by the same word for every choice of lift. -/
theorem fixed_word (central : π.ker ≤ center L) (i j : U →* Q) (inj : Function.Injective i)
    (comm : ∀ x y, Commute (i x) (j y)) (a b : L)
    (right : ∀ x, act (π a) (i x) = j x)
    (diag : ∀ x, act (π b) (i x) = i x * j x)
    (u : U → L) (hu : ∀ x, π (u x) = i x) :
    ∃ s : U →* L, Function.Injective s ∧ (∀ x, π (s x) = i x) ∧
      ∀ x z, π z = i x → s x = delta a b z := by
  have proj (x) : π (delta a b (u x)) = i x := by
    unfold act at right diag
    unfold delta act
    simp only [map_mul, map_inv, hu, right, diag, mul_inv_cancel_right]
  have swap (x y) : Commute (act a (u x)) (delta a b (u y)) := by
    have q : π (act a (u x)) = j x := by simpa [act, hu] using right x
    exact (cross central i _ proj _ (fun z => q.symm ▸ comm z x) y).symm
  let s : U →* L := .mk' (fun x => delta a b (u x)) fun x y =>
    (same central a b (show π (u (x*y)) = π (u x * u y) by simp [hu])).trans (delta_mul _ _ _ _ (swap x y))
  refine ⟨s, ?_, proj, fun x z hz => same central _ _ ((hu x).trans hz.symm)⟩
  intro x y ex
  have e : π (delta a b (u x)) = π (delta a b (u y)) := congrArg π ex
  exact inj ((proj x).symm.trans (e.trans (proj y)))

#print axioms fixed_word
end UniformSection
