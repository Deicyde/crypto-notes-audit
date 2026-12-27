import Cutoff
import AverageThreeSum.Definitions.Problems
import Shared.Probability.Conditioning
import Shared.Complexity.Circuit.Boolean

/-!
An arbitrary input-independent draw of a typed, affordable circuit.
The outer distribution need not be dyadic or efficiently samplable.
Each component may itself use fair coins as allowed by the original cost.
-/

noncomputable section
namespace AverageThreeSum.Audit
open Complexity Cryptography Filter

/-- A deterministic component needs zero coins. The extra projection discards
an empty string and adds no gates. The circuit need only agree on valid inputs. -/
theorem deterministic_local (P : Problem) (s : ℕ) (f : P.Input → P.Output)
    (room : Written.length P.Input + Written.length P.Output ≤ s)
    (g : (Fin (Written.length P.Input) → Bool) → Fin (Written.length P.Output) → Bool)
    (gates : HasCirc g s) (correct : ∀ x, g (wires x) = wires (f x)) :
    Local P s (fun x => Law.pure (f x)) := by
  refine ⟨room, fun x => Law.pure (g x), ?_, fun x => ?_⟩
  · refine ⟨0, Nat.zero_le _, fun x => g x.1, ?_, fun _ => (law_const _).symm⟩
    exact gates.comp_proj (fun j => Or.inl ⟨.inl j, rfl⟩)
  · exact congrArg Law.pure (correct x)

def MixtureAt (P : Problem) (s : ℕ) (p : ℝ) : Prop :=
  ∃ (I : Type) (μ : Law I) (a : I → P.Input → Law P.Output),
    (∀ i, Local P s (a i)) ∧ p ≤ P.success (fun x => μ.bind fun i => a i x)

/-- The success functional is affine for average-case search. -/
def AffineScore (P : Problem) : Prop :=
  ∀ (I : Type) (μ : Law I) (a : I → P.Input → Law P.Output),
    P.success (fun x => μ.bind fun i => a i x) = μ.ex fun i => P.success (a i)

theorem search_affine {X J Γ : Type} [Finite X] [Nonempty X] [Written X]
    [Fintype J] [Written J] [Zero Γ] (sum : X → J → Γ) :
    AffineScore (search sum) := by
  intro I μ a
  exact Law.ex_comm (unif X) μ (fun x i =>
    (a i x).pr fun answer => ∃ j ∈ answer, sum x j = 0)

/-- The selected circuit may depend on the length but cannot depend on the input. -/
theorem select_iff {P : Problem} (affine : AffineScore P) (s : ℕ) (p : ℝ) :
    MixtureAt P s p ↔ ∃ a, Local P s a ∧ p ≤ P.success a := by
  constructor
  · rintro ⟨I,μ,a,small,good⟩
    rw [affine I μ a] at good
    obtain ⟨i,hi⟩ := μ.exists_ex_le fun i => P.success (a i)
    exact ⟨a i,small i,good.trans hi⟩
  · rintro ⟨a,small,good⟩
    exact ⟨Unit,Law.pure (),fun _ => a,fun _ => small,good⟩

def MixtureSolver (R : ℕ → Problem) (a : ℝ) (p : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, MixtureAt (R n) ⌊(n : ℝ) ^ a⌋₊ (p n)

theorem solver_iff {R : ℕ → Problem} (affine : ∀ n, AffineScore (R n))
    (out : ∀ n, (R n).Output) (a : ℝ) (p : ℕ → ℝ) :
    MixtureSolver R a p ↔ HasSolver .size R a p := by
  classical
  let Good (n : ℕ) (f : (R n).Input → Law (R n).Output) :=
    Local (R n) ⌊(n : ℝ) ^ a⌋₊ f ∧ p n ≤ (R n).success f
  constructor
  · intro h
    let A : Algorithm R := fun n =>
      if e : ∃ f, Good n f then Classical.choose e else fun _ => Law.pure (out n)
    have ok : ∀ᶠ n : ℕ in atTop, Good n (A n) := by
      apply Filter.Eventually.mono h
      intro n hn
      have e : ∃ f, Good n f := (select_iff (affine n) _ _).mp hn
      dsimp only [A]
      rw [dif_pos e]
      exact Classical.choose_spec e
    exact ⟨A,(atMost_iff A a).mpr (ok.mono fun _ h => h.1),ok.mono fun _ h => h.2⟩
  · rintro ⟨A,cheap,good⟩
    exact (((atMost_iff A a).mp cheap).and good).mono fun n h =>
      (select_iff (affine n) _ _).mpr ⟨A n,h⟩

/-- A single input sampled independently of the algorithm's coins.
The identity also covers zero mass of solvable inputs. -/
theorem search_condition {X J Γ : Type} [Zero Γ] (sum : X → J → Γ)
    (μ : Law X) (a : X → Law (Option J)) :
    findsSolution sum μ a = (μ.pr fun x => ∃ j, sum x j = 0) *
      findsSolution sum (μ.cond fun x => ∃ j, sum x j = 0) a := by
  classical
  unfold findsSolution
  rw [Law.pr_mul_ex_cond]
  apply μ.ex_congr
  intro x
  split
  · rfl
  · rename_i h
    exact (a x).pr_eq_zero fun _ ⟨j,_,hj⟩ => h ⟨j,hj⟩

#print axioms deterministic_local
#print axioms search_affine
#print axioms select_iff
#print axioms solver_iff
#print axioms search_condition

end AverageThreeSum.Audit
