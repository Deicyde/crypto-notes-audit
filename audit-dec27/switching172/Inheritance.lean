import CircuitBounds.Basics.Switches
import Shared.Probability.Events

/-! Note 172, Lemma 10.2. Even the full random switching property survives
precomposition by a fixed projection. This controls every width-bounded DNF
and every group, including when two distinct terms become the same term. -/

noncomputable section
namespace CircuitBounds.Audit
variable {X Y Z : Type} {k h : ℕ}

def Sat (P : Constraints X) : Prop := ∃ x, ∀ c ∈ P, c x

theorem sat_of_reduces {P : Constraints X} {Q : Constraints Y}
    {p : Projection X Y} (r : p.Reduces P Q) (s : Sat Q) : Sat P := by
  obtain ⟨y,ok⟩ := s
  refine ⟨p.values y,fun c hc => ?_⟩
  rcases r c hc with always | ⟨d,hd,imp⟩
  · exact always y
  · exact imp y (ok d hd)

theorem project_twice (p : Projection X Y) (q : Projection Y Z) (t : Term X) :
    t.project (p.trans q) = (t.project p).project q := by
  have atom (a : Atom X) : a.project (p.trans q) = (a.project p).project q := by
    cases a with
    | const => rfl
    | lit v b => exact (Atom.project_is q (p v) b).symm
  simp only [Term.project,List.map_map,Function.comp_def]
  exact congrArg (fun f : Atom X → Atom Z => List.map f t) (funext atom)

/-- Regroup after projection. Terms with identical first images always go
in the same group. No injectivity or probabilistic independence is needed. -/
theorem grouped (p : Projection X Y) (q : Projection Y Z)
    (F : DNF X) (g : Term Y → Fin (2*k+1)) (i : Fin (2*k+1)) :
    DNF.project (p.trans q) {t | t ∈ F ∧ g (t.project p) = i} =
    DNF.project q {u | u ∈ F.project p ∧ g u = i} := by
  ext u
  constructor
  · rintro ⟨t,⟨mem,idx⟩,rfl⟩
    exact ⟨t.project p,⟨⟨t,mem,rfl⟩,idx⟩,(project_twice p q t).symm⟩
  · rintro ⟨_,⟨⟨t,mem,rfl⟩,idx⟩,rfl⟩
    exact ⟨t,⟨mem,idx⟩,project_twice p q t⟩

/-- The new switching law uses exactly the same depth, width, group
count and error bound. The actual bad event agrees pointwise. -/
theorem precompose {P : Constraints X} {Q : Constraints Y} {R : Constraints Z}
    {p : Projection X Y} (r : p.Reduces P Q) {μ : Law (Projection Y Z)}
    (s : Switches μ Q R k h) : Switches (μ.map (fun q => p.trans q)) P R k h := by
  refine ⟨?_,?_⟩
  · intro z mem
    obtain ⟨q,hq,rfl⟩ := Law.mem_support_map.mp mem
    exact r.trans (s.reduces q hq)
  · intro F narrow
    have short : ∀ t ∈ F.project p, t.length ≤ k := by
      rintro _ ⟨t,mem,rfl⟩
      simpa only [Term.project,List.length_map] using narrow t mem
    obtain ⟨group,good⟩ := s.simplifies (F.project p) short
    refine ⟨fun t => group (t.project p),fun i => ?_⟩
    rw [Law.pr_map]
    simp only [grouped]
    exact good i

def fixed (x : X → Bool) : Projection X Y := fun v => .const (x v)

/-- A constant projection needs zero questions to settle any set of terms,
including the empty set, independently of the old constraints. -/
theorem fixed_simple (x : X → Bool) (Q : Constraints Y) (F : DNF X) (D : ℕ) :
    (F.project (fixed x)).IsSimple Q D := by
  by_cases hit : ∃ t ∈ F, t.Holds x
  · obtain ⟨t,mem,ok⟩ := hit
    refine ⟨.leaf true,Nat.zero_le _,?_,?_⟩
    · intro β _
      exact ⟨t.project (fixed x),⟨t,mem,rfl⟩,fun y _ =>
        (Term.holds_project (fixed x) t y).mpr ok⟩
    · intro β branch
      cases branch
  · refine ⟨.leaf false,Nat.zero_le _,?_,?_⟩
    · intro β branch
      cases branch
    · rintro β _ _ ⟨t,mem,rfl⟩
      exact .inl fun y _ yes => hit ⟨t,mem,(Term.holds_project (fixed x) t y).mp yes⟩

theorem switches_of_sat {P : Constraints X} (s : Sat P) (Q : Constraints Y) (k h : ℕ) :
    ∃ μ, Switches μ P Q k h := by
  classical
  obtain ⟨x,ok⟩ := s
  refine ⟨Law.pure (fixed x),?_,?_⟩
  · intro p hp
    have eq : p = fixed x := by simpa using hp
    subst p
    exact fun c hc => .inl fun _ => ok c hc
  · intro F _
    refine ⟨fun _ => 0,fun i => ?_⟩
    rw [Law.pr_pure,ite_eq_right (not_not.mpr (fixed_simple x Q _ _))]
    positivity

/-- For an original system with a solution, the full existential switching
condition on a replacement is equivalent to the replacement having a solution. -/
theorem switches_iff {P : Constraints X} {Q : Constraints Y} (s : Sat Q) (k h : ℕ) :
    (∃ μ, Switches μ P Q k h) ↔ Sat P := by
  constructor
  · rintro ⟨μ,sw⟩
    obtain ⟨p,hp⟩ := μ.support_nonempty
    exact sat_of_reduces (sw.reduces p hp) s
  · exact fun m => switches_of_sat m Q k h

/-- The converse direction of satisfiability still fails in the presence
of the entire DNF guarantee. This is an abstract implication about the
property, not a statement about the internals of the paper's circuit. -/
theorem separation {P : Constraints X} {Q : Constraints Y}
    (yes : Sat P) (no : ¬ Sat Q) :
    (∀ k h, ∃ μ, Switches μ P Q k h) ∧ ¬ Q.ReducesTo P := by
  refine ⟨switches_of_sat yes Q,?_⟩
  rintro ⟨p,r⟩
  exact no (sat_of_reduces r yes)

#print axioms sat_of_reduces
#print axioms project_twice
#print axioms grouped
#print axioms precompose
#print axioms fixed_simple
#print axioms switches_of_sat
#print axioms switches_iff
#print axioms separation

end CircuitBounds.Audit
