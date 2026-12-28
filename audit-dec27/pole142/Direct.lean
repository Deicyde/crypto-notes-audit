import End142
import Outer

/- Apply the actual theorem of the note, with no supplied reduction. -/
namespace Audit142
open FourSphere

theorem contrast :
    DecidableFrom (·.1.faces) {K : Input | SomeTest (marked K)} ∧
    (¬DecidableFrom (·.1.faces) {K : Input | ShellPass K}) ∧
    (¬DecidableFrom (·.1.faces) {K : Input | LocalTest (marked K)}) ∧
    (¬DecidableFrom (·.1.faces) {K : Input | HasChart (EuclideanSpace ℝ (Fin 5)) K}) ∧
    (¬DecidableFrom (·.1.faces) {K : Input | HasChart (EuclideanHalfSpace 5) K}) :=
  ⟨some_decidable, undecidable_shell sphere_reduction, undecidable_local sphere_reduction,
    undecidable_either_chart sphere_reduction⟩

#print axioms FourSphere.sphere_reduction
#print axioms contrast
end Audit142
