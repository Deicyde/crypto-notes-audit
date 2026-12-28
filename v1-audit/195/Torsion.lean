import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic

/- The relation subgroup may also contain the rows of the matrix and all the
   translation equations. The addition rows alone force exponent dividing p. -/
namespace ShortSystem
open FreeAbelianGroup
variable {p : ℕ} {Q J : Type}
abbrev Name (p : ℕ) (J : Type) := J → ZMod p

theorem killed (R : AddSubgroup (FreeAbelianGroup (Q × Name p J)))
    (rel : ∀ (g : Q) (v w : Name p J), of (g,v) - of (g,v+w) + of (g,w) ∈ R)
    (z : FreeAbelianGroup (Q × Name p J) ⧸ R) : p • z = 0 := by
  let q := QuotientAddGroup.mk' R
  have add (g : Q) (v w : Name p J) : q (of (g,v+w)) = q (of (g,v)) + q (of (g,w)) := by
    have h : of (g,v) - of (g,v+w) + of (g,w) ∈ q.ker := by
      simpa only [q, QuotientAddGroup.ker_mk'] using rel g v w
    rw [AddMonoidHom.mem_ker, map_add, map_sub, sub_add_eq_add_sub, sub_eq_zero] at h
    exact h.symm
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective R z
  change p • q x = 0
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    obtain ⟨g, v⟩ := x
    let f := AddMonoidHom.mk' (fun w => q (of (g,w))) (add g)
    have h : p • v = 0 := by
      funext i
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    change p • f v = 0
    rw [← map_nsmul, h, map_zero]
  | neg x hx => rw [map_neg, smul_neg, hx, neg_zero]
  | add x y hx hy => rw [map_add, smul_add, hx, hy, add_zero]

#print axioms killed
end ShortSystem
