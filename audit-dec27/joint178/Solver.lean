import Resources
import Recursion

/- The computation required by the trial compiler, for the actual
string data and the very same description used in Main.lean. -/
noncomputable section
namespace Audit178
open Complexity GraphIsomorphism Equiv PermGroups

def request (p : Jobs) : Tree → Tree :=
  reply (Fin p.1.1.n) (Fin p.1.1.n) (Finset (Fin p.1.1.n))

theorem computation (schreier : Schreier) (cameron : Cameron) (c : ℕ) :
    Computes (β := fun p : Jobs => Description p.1.1.n)
      (fun p => guarded (enough c p.1.1 (guess p)) (request p)) jobCode
      (fun p => (0 + 1) * Luks.factor c (guess p) (jobSize p))
      fun p => describe p.1.1.toInstance.solution := by
  have res := job_resources (fun p => guarded (enough c p.1.1 (guess p)) (request p)) schreier cameron
  have h : PTime jobCode fun p => p.1.1 := input
  have start := Luks.trial_strings (c := c) (I := fun p : Jobs => p.1.1.toInstance)
    (good := fun p => enough c p.1.1 (guess p)) schreier res
    (by polytime) .self (by polytime) (fun _ => by simp [jobSize]) (fun _ => invariant_univ)
    (fun _ hg => hg) (fun _ => rfl) fits
  refine start.finish fun e' hh sol => ?_
  have h' : PTime e' fun p => p.1.1 := h.pull id hh
  polytime

#print axioms computation
end Audit178
