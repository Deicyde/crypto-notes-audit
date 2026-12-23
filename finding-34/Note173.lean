import DepthHierarchy.Definitions.SequentCalculus

/-!
Does changing the multiplicities of the clauses affect the proof-size
lower bounds in note 173, Theorems 1.1 and 1.2, at a fixed parameter?
Use precisely the same lines in both directions. This deliberately makes
no claim that the size of the input CNF itself is preserved.
-/

namespace Note173
open ProofSystems DepthHierarchy DepthHierarchy.LK
variable {V : Type} {F G : CNF V}

theorem infer_more (h : F ⊆ G) {ps : List (Line V)} {l : Line V}
    (step : Infers F ps l) : Infers G ps l := by
  cases step with
  | clause a => exact .clause (h a)
  | excludedMiddle y => exact .excludedMiddle y
  | weaken w => exact .weaken w
  | cut => exact .cut _ _
  | or Γ t => exact .or Γ t
  | and => exact .and _ _

theorem same_lines {P : Formula V → Prop} {L : List (Line V)}
    (h : F ⊆ G) (proof : Refutation P F L) : Refutation P G L := by
  refine ⟨?_, proof.empty, proof.allowed⟩
  have d := proof.derivation
  clear proof
  induction d with
  | nil => exact .nil
  | cons _ step sub ih => exact .cons ih (infer_more h step) sub

theorem same_refutations (h : ∀ c, c ∈ F ↔ c ∈ G) (P : Formula V → Prop)
    (L : List (Line V)) : Refutation P F L ↔ Refutation P G L :=
  ⟨same_lines (fun {_} hx => (h _).mp hx), same_lines (fun {_} hx => (h _).mpr hx)⟩

theorem same_size_bounds (h : ∀ c, c ∈ F ↔ c ∈ G) (P : Formula V → Prop)
    (bound : Nat → Prop) :
    (∀ L, Refutation P F L → bound (LK.size L)) ↔
    (∀ L, Refutation P G L → bound (LK.size L)) := by
  simp only [same_refutations h P]

theorem main_lower_bounds (h : ∀ c, c ∈ F ↔ c ∈ G) (d k n : Nat)
    (bound : Nat → Prop) :
    ((∀ L, Refutation (Depth (d - 1)) F L → bound (LK.size L)) ↔
     (∀ L, Refutation (Depth (d - 1)) G L → bound (LK.size L))) ∧
    ((∀ L, Refutation (DepthFanIn d k) F L → 2 ^ n ≤ LK.size L) ↔
     (∀ L, Refutation (DepthFanIn d k) G L → 2 ^ n ≤ LK.size L)) :=
  ⟨same_size_bounds h _ bound, same_size_bounds h _ (fun s => 2 ^ n ≤ s)⟩

#print axioms same_refutations
#print axioms main_lower_bounds
end Note173
