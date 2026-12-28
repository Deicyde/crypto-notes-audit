/-- The shift of each remaining coordinate can depend on the first coordinate. -/
theorem audit_fibre [Fintype F] [DecidableEq ι] {Q : ℕ}
    (digits : ∀ s : F, LinearIndependent F fun (e : Fin Q × Fin Q) t =>
      (t + s) ^ e.2.val * (t ^ Q) ^ e.1.val)
    (d : ι) (shift : F → ι → F) (fixed : ∀ t, shift t d = shift 0 d) :
    LinearIndependent F fun (j : ι → Fin Q × Fin Q) (z : ι → F) =>
      ∏ l, (z l + shift (z d) l) ^ (j l).2.val * (z l ^ Q) ^ (j l).1.val := by
  let read (p : F × ({l // l ≠ d} → F)) (l : ι) : F :=
    if h : l ≠ d then p.2 ⟨l, h⟩ else p.1
  refine .of_comp (LinearMap.funLeft F F read) ?_
  have base := linearIndependent_mul_of_fibres (digits (shift 0 d))
    fun t => linearIndependent_prod_of_forall fun l : {l // l ≠ d} => digits (shift t l)
  have inj : Function.Injective fun j : ι → Fin Q × Fin Q =>
      (j d, fun l : {l // l ≠ d} => j l.1) := by
    intro j k h
    apply _root_.funext
    intro l
    by_cases hl : l = d
    · subst l
      exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) ⟨l, hl⟩
  convert base.comp _ inj using 1
  ext j p
  change (∏ l, (read p l + shift (read p d) l) ^ (j l).2.val * (read p l ^ Q) ^ (j l).1.val) = _
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ d]
  have ha : read p d = p.1 := by simp [read]
  have hb (l : {l // l ≠ d}) : read p l = p.2 l := dif_pos l.property
  simp only [ha, hb, fixed, Function.comp_apply]
