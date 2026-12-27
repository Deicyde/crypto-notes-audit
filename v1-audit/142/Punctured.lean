import FourSphere.Homotopy.Hypersurface

/- The geometric assumptions refer to the punctured sets. The surjection goes
   from the punctured complement's group onto the original group. -/

namespace Audit142
open FourSphere Set Topology

variable {E G : Type} [TopologicalSpace E] [Group G] {X B K : Set E}

/-- Every quotient is cyclic, with an explicit generator from the group of the cut. -/
theorem cyclic_image (ambient : IsSimplyConnected X) (inside : B ⊆ X)
    (edge : K ⊆ B) (connected : IsPathConnected K) (interior : IsSimplyConnected (B \ K))
    (flat : ∀ z ∈ X, ∀ N ∈ 𝓝 z, ∃ W ⊆ N, IsFlatNear X B K z W)
    (x : ↥(X \ K)) (q : FundamentalGroup ↥(X \ K) x →* G) (onto : Function.Surjective q) :
    ∃ t : G, ∀ g : G, ∃ k : ℤ, t ^ k = g := by
  obtain ⟨m⟩ := (isPathConnected_of_flat ambient.isPathConnected edge fun z hz =>
    (flat z hz univ Filter.univ_mem).imp fun _ => And.right).nonempty_marking x
  obtain ⟨h, A, powers⟩ := exists_zpowers_of_flat ambient inside edge connected interior flat m.toHolonomy
  refine ⟨q ((A x)⁻¹ * h * ((A x)⁻¹)⁻¹), fun g => ?_⟩
  obtain ⟨y, rfl⟩ := onto g
  obtain ⟨p, rfl⟩ := m.surjective x x y
  obtain ⟨k, hk⟩ := powers p
  refine ⟨k, ?_⟩
  change h ^ k = A x * m.hol p * (A x)⁻¹ at hk
  rw [← map_zpow, conj_zpow, hk, inv_inv, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- The negative output in Theorem 1.3 cannot have such a punctured spanning ball. -/
theorem excludes_free_pair (ambient : IsSimplyConnected X) (inside : B ⊆ X)
    (edge : K ⊆ B) (connected : IsPathConnected K) (interior : IsSimplyConnected (B \ K))
    (flat : ∀ z ∈ X, ∀ N ∈ 𝓝 z, ∃ W ⊆ N, IsFlatNear X B K z W)
    (x : ↥(X \ K)) (q : FundamentalGroup ↥(X \ K) x →* G) (onto : Function.Surjective q)
    (f : FreeGroup (Fin 2) →* G) : ¬Function.Injective f := by
  obtain ⟨t, gen⟩ := cyclic_image ambient inside edge connected interior flat x q onto
  intro inj
  obtain ⟨i, hi⟩ := gen (f (.of 0))
  obtain ⟨j, hj⟩ := gen (f (.of 1))
  have same : (.of 0 * .of 1 : FreeGroup (Fin 2)) = .of 1 * .of 0 := inj (by
    rw [map_mul, map_mul, ← hi, ← hj]
    exact Commute.zpow_zpow_self t i j)
  exact absurd same (by decide)

#print axioms cyclic_image
#print axioms excludes_free_pair
end Audit142
