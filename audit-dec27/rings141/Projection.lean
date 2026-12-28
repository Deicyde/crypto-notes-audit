import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace TractableCSP.Audit141
open scoped QuotientGroup

theorem pick (p : ℕ) [Fact p.Prime] {T : Type} [AddCommGroup T] [Module (ZMod p) T]
    (x : T) (h : x ≠ 0) : ∃ f : T →+ ZMod p, f x = 1 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (ZMod p) h
  exact ⟨l.toAddMonoidHom,hl⟩

theorem projection {p : ℕ} [Fact p.Prime] (R : Type) [CommRing R]
    (proper : ¬ IsUnit (p : R)) : ∃ f : R →+ ZMod p, f 1 = 1 := by
  let J := Ideal.span ({(p:R)} : Set R)
  have ne : J ≠ ⊤ := fun eq => proper (Ideal.span_singleton_eq_top.mp eq)
  let nt : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr ne
  have zero : (p : R ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J),Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let action : Module (ZMod p) (R ⧸ J) :=
    AddCommGroup.zmodModule (n := p) (fun x => by rw [nsmul_eq_mul,zero,zero_mul])
  obtain ⟨l, hl⟩ := pick p (1 : R ⧸ J) one_ne_zero
  exact ⟨l.comp (Ideal.Quotient.mk J).toAddMonoidHom, by change l (Ideal.Quotient.mk J 1) = 1;rw [map_one,hl]⟩

#print axioms pick
#print axioms projection
end TractableCSP.Audit141
