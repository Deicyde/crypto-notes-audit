import PartitionRank.Halving.Construction

/-!
Full conditioning in Note 211. The dimension calculation and lower estimates
adapt PartitionRank/Halving/Construction.lean, keeping the information before
the final entropy comparison. No IsFamily assumption is used.
-/

namespace PartitionRank.FullConditioning

open Function Matrix Fintype MvPolynomial Module

noncomputable section

/-- The start and the specified one-step laws uniquely determine the whole draw.
No positivity of any particular history is required. -/
theorem sequential_unique {U M : Type} [Zero M] {d : ℕ}
    {μ ν : Law (U × (Fin d → M))} {κ : Fin d → U × (Fin d → M) → Law M}
    (start : μ.map Prod.fst = ν.map Prod.fst)
    (left : ∀ i : Fin d, HasCondLaw μ (·.2 i) (fun ω => (ω.1, tailFrom (i + 1) ω.2)) (κ i))
    (right : ∀ i : Fin d, HasCondLaw ν (·.2 i) (fun ω => (ω.1, tailFrom (i + 1) ω.2)) (κ i)) :
    μ = ν := by
  let suffix (j : ℕ) (ω : U × (Fin d → M)) := (ω.1, tailFrom j ω.2)
  have last : μ.map (suffix d) = ν.map (suffix d) := by
    have eq : suffix d = fun ω => (ω.1, 0) := by
      funext ω
      refine Prod.ext rfl ?_
      funext i
      exact ite_eq_right (Nat.not_le.mpr i.isLt)
    rw [eq]
    exact congrArg (fun p : Law U => p.map fun u => (u, (0 : Fin d → M))) start
  have step (j : ℕ) (hj : j < d) (ih : μ.map (suffix (j + 1)) = ν.map (suffix (j + 1))) :
      μ.map (suffix j) = ν.map (suffix j) := by
    let i : Fin d := ⟨j, hj⟩
    have history : (μ.map fun ω => (ω.1, tailFrom (i + 1) ω.2)) =
        (ν.map fun ω => (ω.1, tailFrom (i + 1) ω.2)) := ih
    have eq := (left i).joint_eq
    rw [history] at eq
    let put (p : (U × (Fin d → M)) × M) := (p.1.1, update p.1.2 i p.2)
    have rebuild (ω : U × (Fin d → M)) :
        put ((ω.1, tailFrom (i + 1) ω.2), ω.2 i) = suffix j ω := by
      refine Prod.ext rfl ?_
      funext a
      change update (tailFrom (i + 1) ω.2) i (ω.2 i) a = tailFrom j ω.2 a
      by_cases e : a = i
      · subst a
        rw [update_self]
        exact (ite_eq_left (show j ≤ i.val from le_rfl)).symm
      · rw [update_of_ne e]
        have iff : i.val + 1 ≤ a.val ↔ j ≤ a.val := by
          have hi : i.val = j := rfl
          omega
        simp only [tailFrom, iff]
    have joint := eq.trans (right i).joint_eq.symm
    simpa only [Law.map_map, rebuild] using congrArg (fun p => p.map put) joint
  exact Nat.decreasingInduction (motive := fun j _ => μ.map (suffix j) = ν.map (suffix j))
    step last (Nat.zero_le d)

/-- A complete path has positive probability iff the start and each transition
are supported. Only conditional statements about positive-mass suffixes are used. -/
theorem sequential_support {U M : Type} [Zero M] {d : ℕ}
    {μ : Law (U × (Fin d → M))} {κ : Fin d → U × (Fin d → M) → Law M}
    (steps : ∀ i : Fin d, HasCondLaw μ (·.2 i) (fun ω => (ω.1, tailFrom (i + 1) ω.2)) (κ i))
    (u : U) (x : Fin d → M) :
    (u, x) ∈ μ.support ↔ u ∈ (μ.map Prod.fst).support ∧
      ∀ i : Fin d, x i ∈ (κ i (u, tailFrom (i + 1) x)).support := by
  constructor
  · intro h
    exact ⟨Law.mem_support_map.mpr ⟨_, h, rfl⟩, fun i => (steps i).mem_support h⟩
  · rintro ⟨hu, hx⟩
    let ok (j : ℕ) := ∃ ω ∈ μ.support, ω.1 = u ∧ ∀ a : Fin d, j ≤ a.val → ω.2 a = x a
    have last : ok d := by
      obtain ⟨ω, hw, he⟩ := Law.mem_support_map.mp hu
      exact ⟨ω, hw, he, fun a ha => (Nat.not_le.mpr a.isLt ha).elim⟩
    have step (j : ℕ) (hj : j < d) (ih : ok (j + 1)) : ok j := by
      let i : Fin d := ⟨j, hj⟩
      obtain ⟨ω, hw, he, ht⟩ := ih
      have hist : (u, tailFrom (i + 1) x) ∈ (μ.map fun z => (z.1, tailFrom (i + 1) z.2)).support :=
        Law.mem_support_map.mpr ⟨ω, hw, Prod.ext he (tailFrom_eq_iff.mpr ht)⟩
      have joint : ((u, tailFrom (i + 1) x), x i) ∈
          (μ.map fun z => ((z.1, tailFrom (i + 1) z.2), z.2 i)).support := by
        rw [(steps i).joint_eq]
        exact Law.mem_support_bind.mpr ⟨_, hist, Law.mem_support_map.mpr ⟨_, hx i, rfl⟩⟩
      obtain ⟨z, hz, eq⟩ := Law.mem_support_map.mp joint
      simp only [Prod.mk.injEq, tailFrom_eq_iff] at eq
      refine ⟨z, hz, eq.1.1, fun a ha => ?_⟩
      by_cases h : a = i
      · subst a
        exact eq.2
      · have hi : i.val = j := rfl
        exact eq.1.2 a (by omega)
    obtain ⟨ω, hw, he, ht⟩ := Nat.decreasingInduction (motive := fun j _ => ok j) step last (Nat.zero_le d)
    have eq : ω = (u, x) := Prod.ext he (funext fun a => ht a (Nat.zero_le _))
    exact eq ▸ hw

variable {K : Type} [Field K] {d : ℕ} {σ : Type}

abbrev Draw (K : Type) [Field K] (d : ℕ) (σ : Type) :=
  (Fin d → σ → K) × (Fin d → σ → MvPolynomial (Fin d) K)

abbrev Evaluated (K : Type) [Field K] (d : ℕ) (σ : Type) :=
  Draw K d σ × (Fin d → K)

/-- Y_i in the paper, with the uniform center last. No polynomial coefficient
of an argument of index strictly larger than i has been discarded. -/
def history (i : Fin d) (ω : Evaluated K d σ) :=
  ((ω.1.1, tailFrom (i + 1) ω.1.2), ω.2)

variable [Fintype K] {ν : Law (Draw K d σ)}

/-- Conditional entropy of the projection ψ of the jet, retaining Y_i. -/
def fullEntropy {A : Type} [CommRing A] [Algebra K A] (ν : Law (Draw K d σ))
    (ψ : Jet (Fin d) K →ₐ[K] A) (i : Fin d) : ℝ :=
  condEntropy K (ν.prod (unif (Fin d → K)))
    (fun ω a => ψ (jetAt ω.2 (ω.1.2 i a))) (history i)

/-- Projecting Y_i down to exactly what IsFamily keeps. -/
theorem forget {A : Type} [CommRing A] [Algebra K A] (ψ : Jet (Fin d) K →ₐ[K] A) (i : Fin d) :
    fullEntropy ν ψ i ≤
      condEntropy K (atRandomPoint ν) (fun ω a => ψ (ω.jet i a)) fun ω => (ω.u, tailFrom (i + 1) ω.jet) := by
  rw [atRandomPoint, condEntropy_map]
  unfold fullEntropy history
  apply condEntropy_le_of_determines
  simp +contextual only [Prod.mk.injEq, tailFrom_eq_iff, implies_true, and_self]

variable [Fintype σ] [DecidableEq σ] {F : Tensor K d σ}

/-- Both inequalities (6.4), with direct point evaluation in the first and
all square-free coefficients in the second. -/
def FullBounds (F : Tensor K d σ) (ν : Law (Draw K d σ)) : Prop :=
  ∀ i : Fin d,
    card σ - (1 + tolerance d) * F.stepRank (atRandomPoint ν) i ≤
      condEntropy K (ν.prod (unif (Fin d → K)))
        (fun ω a => aeval ω.2 (ω.1.2 i a)) (history i) ∧
    2 ^ d * (card σ - (1 + tolerance d) * F.stepRank (atRandomPoint ν) i) ≤
      condEntropy K (ν.prod (unif (Fin d → K)))
        (fun ω a => jetAt ω.2 (ω.1.2 i a)) (history i)

variable [NeZero d]

theorem sweep_unique {ν' : Law (Draw K d σ)} (h : IsSweep F ν) (h' : IsSweep F ν') : ν = ν' :=
  sequential_unique (h.start.trans h'.start.symm) h.step h'.step

/-- The full sweep assigns positive mass to exactly the starting zeros and
polynomials satisfying the degree bounds and all the polynomial identities. -/
theorem sweep_support (h : IsSweep F ν) (u : Fin d → σ → K)
    (f : Fin d → σ → MvPolynomial (Fin d) K) :
    (u, f) ∈ ν.support ↔ F u = 0 ∧
      (∀ i a t, (f i a).degreeOf t < degreeBound d i) ∧
      ∀ i : Fin d, F.eval (splice i u f) = 0 := by
  constructor
  · intro hw
    have hu := ((sequential_support h.step u f).mp hw).1
    rw [h.start] at hu
    obtain ⟨v, hv⟩ := mem_support_law.mp hu
    refine ⟨hv ▸ v.2, fun i => (mem_degreeLT (degreeBound_pos i)).mp (h.mem_solutions hw i).1,
      fun i => h.stages hw i.isLt.le⟩
  · rintro ⟨hu, hd, hs⟩
    refine (sequential_support h.step u f).mpr ⟨?_, fun i => ?_⟩
    · rw [h.start]
      exact mem_support_law.mpr ⟨⟨u, hu⟩, rfl⟩
    · have ht : F.system i u (tailFrom (i + 1) f) = F.system i u f :=
        F.system_congr (fun _ _ => rfl) fun _ hj => ite_eq_left hj
      have mem : f i ∈ solutions (F.system i u (tailFrom (i + 1) f)) (degreeBound d i) := by
        rw [ht]
        exact ⟨(mem_degreeLT (degreeBound_pos i)).mpr (hd i), (F.system_mulVec_new ..).trans (hs i)⟩
      exact mem_support_law.mpr ⟨⟨f i, mem⟩, rfl⟩

/-- Positive probability in the actual record distribution is equivalent to a
lift with one common center and all the original degree bounds. -/
theorem record_support (h : IsSweep F ν) (s : Sample K d σ) :
    s ∈ (atRandomPoint ν).support ↔
      ∃ (f : Fin d → σ → MvPolynomial (Fin d) K) (α : Fin d → K),
        F s.u = 0 ∧ (∀ i a t, (f i a).degreeOf t < degreeBound d i) ∧
        (∀ i : Fin d, F.eval (splice i s.u f) = 0) ∧
        (fun i a => jetAt α (f i a)) = s.jet := by
  constructor
  · intro hs
    obtain ⟨⟨⟨u, f⟩, α⟩, hm, rfl⟩ := Law.mem_support_map.mp hs
    obtain ⟨hu, hd, he⟩ := (sweep_support h u f).mp (Law.mem_support_prod.mp hm).1
    exact ⟨f, α, hu, hd, he, rfl⟩
  · rintro ⟨f, α, hu, hd, he, hj⟩
    have hm := (sweep_support h s.u f).mpr ⟨hu, hd, he⟩
    refine Law.mem_support_map.mpr ⟨((s.u, f), α), Law.mem_support_prod.mpr ⟨hm, mem_support_unif α⟩, ?_⟩
    change Sample.mk s.u (fun i a => jetAt α (f i a)) = s
    rw [hj]

/-- Exact conditional entropy before passing to the recorded data. -/
theorem dimension {A : Type} [CommRing A] [Algebra K A] [Finite A]
    (h : IsSweep F ν) (ψ : Jet (Fin d) K →ₐ[K] A) (i : Fin d) :
    fullEntropy ν ψ i = ν.ex fun ω => (unif _).ex fun α =>
      finrank K (values (ψ.comp (jetAt α)) (solutions (F.system i ω.1 ω.2) (degreeBound d i))) := by
  have step := (h.step i).prod (unif (Fin d → K))
  have uniform := step.condEntropy_eq (K := K) fun y => (ψ.comp (jetAt y.2)).toLinearMap.compLeft σ
  refine uniform.trans ?_
  rw [Law.ex_prod]
  refine Law.ex_congr ν fun ω => ?_
  have ht : F.system i ω.1 (tailFrom (i + 1) ω.2) = F.system i ω.1 ω.2 :=
    F.system_congr (fun _ _ => rfl) fun _ hj => ite_eq_left hj
  rw [← ht]

/-- The bounds at the paper's exact large-field threshold. -/
theorem full_bounds (h : IsSweep F ν) (large : 4 ^ (d + 1) ^ 2 ≤ card K) :
    FullBounds F ν := by
  have rank (i) : F.stepRank (atRandomPoint ν) i = ν.ex fun ω => meanRank (F.system i ω.1 ω.2) := by
    simp only [meanRank, Tensor.system_map, ← const_jetAt]
    rfl
  have fill (i : Fin d) (ω) (hω : ω ∈ ν.support) :=
    solutions_nearly_fill (tolerance_le_one (d := d)) (degreeBound_pos (d := d) i) (dvd_mul_right 2 _)
      ((degreeBound_le i).trans large)
      (F.degreeOf_system_le (fun j a t => ((mem_degreeLT (degreeBound_pos j)).1 (h.mem_solutions hω j).1 a t).le) i ω.1)
      (by rw [card_fin]; exact sum_degreeBound_le i)
  intro i
  constructor
  · have lower := ν.ex_mono_support fun ω hω => (fill i ω hω).1
    simp only [Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← rank] at lower
    have he := dimension h Jet.const i
    have value (α : Fin d → K) : Jet.const.comp (jetAt α) = aeval α := AlgHom.ext (const_jetAt α)
    simp only [fullEntropy, const_jetAt] at he
    refine lower.trans_eq (Eq.trans ?_ he.symm)
    exact Law.ex_congr _ fun ω => Law.ex_congr _ fun α => by rw [value]
  · have lower := ν.ex_mono_support fun ω hω => (fill i ω hω).2
    simp only [Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← rank] at lower
    rw [card_fin] at lower
    exact lower.trans_eq (dimension h (AlgHom.id K _) i).symm

/-- Project the stronger bounds to the precise upstream interface.
This step requires no further lower bound on the size of the field. -/
theorem toFamily (h : IsSweep F ν) (b : FullBounds F ν) : IsFamily F (tolerance d) (atRandomPoint ν) := by
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩
  · have zeros : (0 : ℝ) < Nat.card {u // F u = 0} := mod_cast Nat.card_pos
    have all : (0 : ℝ) < Nat.card (Fin d → σ → K) := mod_cast Nat.card_pos
    have marginal : (atRandomPoint ν).map (·.u) = ν.map Prod.fst :=
      Law.ext' fun φ => by simp [atRandomPoint, Law.ex_prod]
    rw [entropy, marginal, h.start, Map.arank, pr_unif', Real.logb_div zeros.ne' all.ne', logb_card K (Fin d → σ → K)]
    exact (entropy_unif K Subtype.val_injective).trans (by simp [finrank_pi_fintype])
  · intro _ hω i hi
    obtain ⟨⟨ω, α⟩, mem, rfl⟩ := Law.mem_support_map.1 hω
    refine _root_.funext fun w => ?_
    rw [← map_splice, ← F.map_eval, h.stages (Law.mem_support_prod.1 mem).1 hi]
    exact map_zero _
  · have hf := forget (ν := ν) Jet.const i
    simp only [fullEntropy, const_jetAt] at hf
    exact (b i).1.trans hf
  · exact (b i).2.trans (forget (ν := ν) (AlgHom.id K _) i)

/-- A unique full sweep, with the stronger conclusions and the exact family law
needed downstream, all for the same tensor and the same sample. -/
theorem unique_full (F : Tensor K d σ) (large : 4 ^ (d + 1) ^ 2 ≤ card K) :
    ∃! ν : Law (Draw K d σ), IsSweep F ν ∧ FullBounds F ν ∧ IsFamily F (tolerance d) (atRandomPoint ν) := by
  obtain ⟨ν, h⟩ := exists_isSweep F
  have b := full_bounds h large
  exact ⟨ν, ⟨h, b, toFamily h b⟩, fun _ h' => sweep_unique h'.1 h⟩

#print axioms sequential_unique
#print axioms sequential_support
#print axioms sweep_unique
#print axioms sweep_support
#print axioms record_support
#print axioms dimension
#print axioms full_bounds
#print axioms forget
#print axioms toFamily
#print axioms unique_full

end
end PartitionRank.FullConditioning
