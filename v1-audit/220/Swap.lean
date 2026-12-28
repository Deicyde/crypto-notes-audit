/-- Use both primed systems, with the original a in the fifth position. -/
theorem IsSecondSample.audit_swap {S : Finset (Label ⊕ Label) → ℝ} {h : Finset Label → ℝ} {err : ℝ}
    (sample : IsSecondSample {c, d} needed S h err) (basic : Basic S) (empty : h ∅ = 0) : 0 ≤ ZY h a b c d + 84 * err := by
  have five := basic.five_systems_collected (a := inr a) (b := inr b) (c := inl c) (d := inl d) (e := inl a) (by decide)
  have extra := basic.strong_subadditivity {inl b} {inr a, inr b} {inl a, inl c, inl d} (by decide) (by decide) (by decide)
  have first := sample.first
  have second (X Y : Finset Label) (left : X ⊆ {c, d}ᶜ := by decide) (right : Y ⊆ {c, d} := by decide)
      (want : X ∪ Y ∈ needed := by decide) :=
    abs_le.1 (sample.second X left Y right want)
  have pairs := And.intro (And.intro (second {a} {c}) (second {a} {d})) (And.intro (second {b} {c}) (second {b} {d}))
  have rest := And.intro (second {a, b} ∅) (And.intro (second {a} {c,d}) (second {b} {c,d}))
  have independent := sample.independent
  rw [show ({c, d}ᶜ : Finset Label) = {a, b} by decide, show (univ : Finset Label) = {a, b, c, d} by decide] at independent
  simp only [needed, forall_mem_insert, mem_singleton, forall_eq, abs_le] at first
  simp only [primed, unprimed, image_insert, image_singleton, image_empty, card_empty, card_singleton,
    show ({c, d} : Finset Label).card = 2 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at first pairs rest independent
  simp only [ZY, info, condInfo, condEntropy, union_empty] at five extra rest independent ⊢
  simp only [insert_eq, union_assoc, union_comm, union_left_comm] at five extra first pairs rest independent ⊢
  casesm* _ ∧ _
  linarith
