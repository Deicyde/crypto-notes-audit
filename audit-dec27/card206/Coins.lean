import RealLDC.Codes.Decoders
import Mathlib.Probability.Distributions.Geometric

/- A single countable experiment picks both a small query set and a
   candidate number. No input-dependent distribution is needed. -/
noncomputable section
namespace Audit206
open Finset RealLDC ProbabilityTheory
open Cryptography (QueryAlg HasQueries)

variable {𝔽 : Type} [Zero 𝔽] {n q : ℕ}

theorem enumerate (s : Set 𝔽) (hs : s.Countable) :
    ∃ f : ℕ → 𝔽, ∀ y ∈ s, ∃ b, f b = y := by
  have : Countable ↥(insert (0 : 𝔽) s) := (hs.insert 0).to_subtype
  have : Nonempty ↥(insert (0 : 𝔽) s) := ⟨⟨0,Set.mem_insert _ _⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat ↥(insert (0 : 𝔽) s)
  refine ⟨fun i => (f i).val,fun y hy => ?_⟩
  obtain ⟨b,hb⟩ := hf ⟨y,Set.mem_insert_of_mem _ hy⟩
  exact ⟨b,congrArg Subtype.val hb⟩

theorem sample_lists (A : Finset (Fin n) → (Fin n → 𝔽) → Set 𝔽)
    (small : ∀ σ w, (A σ w).Countable)
    (locality : ∀ σ w w', (∀ i ∈ σ, w i = w' i) → A σ w = A σ w') (q : ℕ) :
    ∃ D : Decoder 𝔽 n q, ∀ σ : Finset (Fin n), σ.card ≤ q → ∀ w y, y ∈ A σ w →
      ∃ ε > 0, D.Outputs w y ε := by
  classical
  let fill (σ : Finset (Fin n)) (a : ↥σ → 𝔽) (i : Fin n) :=
    if h : i ∈ σ then a ⟨i,h⟩ else 0
  choose f hf using fun (σ : Finset (Fin n)) (a : ↥σ → 𝔽) =>
    enumerate (A σ (fill σ a)) (small _ _)
  have tree (σ : Finset (Fin n)) (b : ℕ) : ∃ T : QueryAlg (Fin n) 𝔽 𝔽, T.AtMost q ∧
      (σ.card ≤ q → ∀ w, T.run w = f σ (fun i => w i.val) b) := by
    by_cases cap : σ.card ≤ q
    · obtain ⟨T,bound,run⟩ := (HasQueries.pi fun i : ↥σ =>
        HasQueries.query (R := 𝔽) i.val).map fun a => f σ a b
      exact ⟨T,bound.mono (by simpa using cap),fun _ => run⟩
    · exact ⟨.ret 0,by simp,fun h => (cap h).elim⟩
  choose T bound run using tree
  obtain ⟨e,he⟩ := exists_surjective_nat (Finset (Fin n) × ℕ)
  let p : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have h₀ : p ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [p] at this
  have h₁ : p ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [p] at this
  refine ⟨⟨ℕ,geometricMeasure p,fun t => T (e t).1 (e t).2,
    fun t => bound (e t).1 (e t).2⟩,?_⟩
  intro σ cap w y hy
  let a : ↥σ → 𝔽 := fun i => w i.val
  have agree : y ∈ A σ (fill σ a) := by
    rw [locality σ (fill σ a) w (fun i hi => by simp [fill,hi,a])]
    exact hy
  obtain ⟨b,hb⟩ := hf σ a y agree
  obtain ⟨t,ht⟩ := he (σ,b)
  refine ⟨_,geometricMeasure_real_singleton_pos h₀ h₁ t,{t},
    measurableSet_singleton _,le_rfl,?_⟩
  intro z hz
  have zt : z = t := hz
  subst z
  change (T (e t).1 (e t).2).run w = y
  rw [ht]
  exact (run σ b cap w).trans hb

#print axioms enumerate
#print axioms sample_lists
end Audit206
