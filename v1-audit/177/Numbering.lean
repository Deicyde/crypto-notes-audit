/-- The independent input to the argument is the ability to print the numbered standard formulas. -/
def Printable : Prop :=
  ∃ (n : ℕ → ℕ) (number : ∀ i, (standard (i + 2)).Variable ≃ Fin (n i)),
    ExplicitCNFs (fun i => rename (number i) (standard (i + 2)).formula)

theorem exists_family (printable : Printable) :
    ∃ (n : ℕ → ℕ) (Φ : ∀ i, CNF (Fin (n i))), ExplicitCNFs Φ ∧ ∀ᶠ i in atTop, Separates (i + 2) (Φ i) := by
  obtain ⟨n, number, printed⟩ := printable
  exact ⟨n, _, printed, (eventually_shift standard_separates).mono fun i h => h.rename (number i)⟩
