import Construction
import Implication
namespace WordEquations.Double

theorem from_construction : Projection := by
  obtain ⟨M, mul⟩ := definable_product Bool
  intro d f
  obtain ⟨reg, occurs, exactSet⟩ := reduction_correct mul f
  exact ⟨reduction M _ (termsOf f), reg.1.isRegular, occurs 0 (by omega), exactSet⟩

theorem via_construction (poly : PolynomialRepresentation) :
    RegularEquationsAreUndecidable ∧ StrictlyRegularEquationsAreUndecidable :=
  consequence poly from_construction

end WordEquations.Double
