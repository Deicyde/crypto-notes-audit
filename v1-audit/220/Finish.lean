theorem audit_linear (ρ : State System) : 0 ≤ penalizedZY (32592 / 5) ρ.entropy := by
  have copies := ρ.basic.audit_rows (by decide)
  unfold penalizedZY
  linarith [audit_copies ρ copies.2]

theorem inequality_holds : InequalityHolds := fun ρ => by
  have nonneg := (ρ.basic.audit_rows (by decide)).1
  have improved := audit_linear ρ
  unfold penalizedZY at improved ⊢
  linarith

end QuantumEntropy
