import Family
import Hidden

/- Guarded version of the proof of Refutes.lift in Note 173,
Arithmetic/Provable/Lift.lean. The original global premise concerning
every address has been replaced by one only about occurring variables. -/
namespace Active173
open DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable

theorem guarded {η : Family} {i : ℕ} (refutes : Refutes (i + 1) η) :
    Refutes (i + 2) (next η) := by
  intro M _ α T a pos sat
  have T₁ : Induction 1 α := T.mono (by omega)
  have T₂ : Induction 2 α := T.mono (by omega)
  have root := oneUncolored_root T₁ pos fun C hC => sat C (.inl hC)
  have one (y) (hy : Used η a y) : OneUncolored α a (tuple [y]) :=
    (linked T₁ fun C hC => sat C (.inr (.inl ⟨y,small hy,hy,hC⟩))).oneUncolored T₂ pos root
  refine refutes M (picked η α a) ((delta_picked one).induction T) a pos fun c hc => ?_
  by_contra false_clause
  have used (j) := seen hc j
  have L (j) : Linked α a (clauseChain c j) :=
    linked T₁ fun C hC => sat C (.inr (.inr (η.some hc (.inr ⟨j,.inl hC⟩))))
  obtain ⟨⟨r, hr, uncolored⟩, unique⟩ := (L 0).oneUncolored T₂ pos (one _ (used 0))
  have zero (j) : ¬IsTrue α (holds c j a r true) := by
    have start : HidesZero α a c j 0 := by
      obtain ⟨s, hs, h⟩ := (one _ (used j)).some
      refine ⟨s, hs, by rwa [Chain.table_zero], fun H => false_clause (clauseTrue_of_isTrue j ?_)⟩
      rw [IsTrue, picked, and_iff_right (used j), hidden_iff (small (used j)) (one _ (used j)) hs h]
      rw [holds, ite_eq_left rfl] at H
      split_ifs at H with even <;> rw [isTrue_literal] at H
      exacts [iff_of_false (by simpa using H) (not_not.2 even), iff_of_true (by simpa using H) even]
    obtain ⟨s, hs, h, zero⟩ := start.last T₂ (L j) fun C hC =>
      sat C (.inr (.inr (η.some hc (.inr ⟨j,.inr hC⟩))))
    rw [Chain.table_last pos] at h
    rwa [unique r hr s hs uncolored h]
  obtain h | h | h := sat _ (.inr (.inr (η.some hc (.inl ⟨r,hr,rfl⟩))))
  exacts [zero 0 h,zero 1 h,zero 2 h]

theorem refutes : ∀ d, Refutes (d + 2) (family d)
  | 0 => refutes_orderings
  | d+1 => guarded (refutes d)

#print axioms guarded
#print axioms refutes
end Active173
