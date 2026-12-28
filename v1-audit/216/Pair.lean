import Support

open Finset MeasureTheory
namespace Bisection.Reads

variable {V : Type} [Fintype V]
abbrev Samples (V : Type) := V × Bool → ℝ
abbrev Table (V : Type) := (V → Bool) → (V → Bool)

def draw (s : V → Bool) (x : Samples V) : V → ℝ := fun i => x (i, s i)

theorem measurable_draw (s : V → Bool) : Measurable (draw s) :=
  Measurable.of_eval fun i => measurable_pi_apply (i, s i)

/-- Keep the colorings of all choices of one of two labels per vertex.
Each choice and its complement are independent copies of the same coloring. -/
theorem table_law (col : (V → ℝ) → V → Bool) (meas : Measurable col) (μ : Law (V → Bool))
    (law : ∀ A, μ.pr A = (uniforms V).real {x | A (col x)}) :
    ∃ ν : Law (Table V), (∀ t ∈ ν.support, ∃ x, t = fun s => col (draw s x)) ∧
      ∀ s : V → Bool, ν.map (fun t => (t (fun i => !s i), t s)) = μ.prod μ := by
  classical
  let H : Samples V → Table V := fun x s => col (draw s x)
  have mh : Measurable H := Measurable.of_eval fun s => meas.comp (measurable_draw s)
  obtain ⟨ν, joint⟩ := exists_law (uniforms (V × Bool)) mh
  have marginal (s : V → Bool) (a : V → Bool) :
      (uniforms (V × Bool)).real {x | H x s = a} = μ.pr (· = a) := by
    have push : (uniforms (V × Bool)).map (draw s) = uniforms V :=
      Measure.pi_map_comp uniform (e := fun i => (i, s i)) (fun _ _ eq => congrArg Prod.fst eq)
    rw [law, ← push]
    exact congrArg ENNReal.toReal (Measure.map_apply (measurable_draw s) (meas (.singleton a))).symm
  refine ⟨ν, ?_, fun s => Law.ext_pr ?_⟩
  · intro t ht
    by_contra hn
    have z : ν.pr (· = t) = 0 := by
      rw [joint, show {x | H x = t} = ∅ from Set.eq_empty_of_forall_notMem fun x e => hn ⟨x, Eq.symm e⟩]
      simp
    exact (Law.mass_pos ht).ne' z
  · rintro ⟨a,b⟩
    let r : V → Bool := fun i => !s i
    have dep (u : V → Bool) : DependsOn (fun x => H x u) {p | p.2 = u p.1} := by
      intro x y e
      exact congrArg col (funext fun i => e (i, u i) rfl)
    have ind : ProbabilityTheory.IndepFun (fun x => H x r) (fun x => H x s) (uniforms (V × Bool)) := by
      rw [show uniforms (V × Bool) = _ from (Measure.infinitePi_eq_pi fun _ => uniform).symm]
      refine indepFun_of_dependsOn _ mh.eval mh.eval (dep r) (dep s) (Set.disjoint_left.2 ?_)
      rintro ⟨i,c⟩ (h : c = !s i) (e : c = s i)
      exact Bool.not_ne_self _ (h.symm.trans e)
    have factor := congrArg ENNReal.toReal
      (ind.measure_inter_preimage_eq_mul {a} {b} (.singleton _) (.singleton _))
    rw [ENNReal.toReal_mul] at factor
    simp only [Law.pr_map, Prod.mk.injEq, Prod.ext_iff]
    rw [joint, Law.pr_prod_and μ μ (· = a) (· = b), ← marginal r a, ← marginal s b]
    exact factor

end Bisection.Reads
