import Mathlib.Computability.RE

/-! Adding disjoint recursively enumerable hits never makes an
undecidable recursively enumerable forward test decidable. -/
namespace Guard190

variable {X : Type} [Primcodable X] {F B C : X → Prop}

/-- On a negative combined answer the complement of F is automatic.
On a positive answer, semidecide B. -/
theorem complement (back : REPred B) (combined : ComputablePred C)
    (exactly : ∀ x, C x ↔ F x ∨ B x) (apart : ∀ x, F x → ¬B x) :
    REPred fun x => ¬F x := by
  classical
  unfold REPred at back
  have program := Partrec.cond combined.decide back (Decidable.Partrec.const' (Part.some ()))
  refine program.dom_re.of_eq fun x => ?_
  by_cases yes : C x
  · have h : B x ↔ ¬F x :=
      ⟨fun b f => apart x f b, fun nf => ((exactly x).mp yes).resolve_left nf⟩
    simpa [yes, Part.dom_iff_mem, Part.mem_assert_iff] using h
  · have nf : ¬F x := fun f => yes ((exactly x).mpr (.inl f))
    simp [yes, nf]

theorem still_undecidable (forward : REPred F) (back : REPred B)
    (exactly : ∀ x, C x ↔ F x ∨ B x) (apart : ∀ x, F x → ¬B x)
    (hard : ¬ComputablePred F) : ¬ComputablePred C :=
  fun combined => hard (ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨forward, complement back combined exactly apart⟩)

#print axioms complement
#print axioms still_undecidable
end Guard190
