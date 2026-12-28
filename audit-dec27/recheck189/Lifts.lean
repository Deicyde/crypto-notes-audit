import Section
import Mathlib.Algebra.Group.Int.TypeTags

/-! A recheck of the central extension issue in Note 189. The two definitions
in the first section are copied from the pinned CollatzGroup.lean (CC0). -/

namespace Recheck189

section Characters

variable {G : Type} [Group G] {m : ℕ} {a g : ℕ → ℕ}

def stored (x t : G) (n : ℕ) : G := x ^ n * t * (x ^ n)⁻¹

def Relations (a g : ℕ → ℕ) (x t k : G) (s : Fin m → G) : Prop :=
  k * t = t * k ∧ ∀ r, k * s r = s r * k ∧ s r * x ^ m = x ^ a r * s r ∧ s r * stored x t r = stored x t (g r) * s r

theorem character (m : ℕ) (a g : ℕ → ℕ) :
    Relations (m := m) a g (1 : Multiplicative ℤ) 1 (.ofAdd 1) (fun _ => 1) := by
  simp [Relations, stored]

end Characters

open Function Subgroup

variable {V G E L : Type} [Group V] [Group G] [Group E] [Group L]

/-- The universal property including uniqueness of the lifting map. -/
def Universal (π : V →* G) : Prop :=
  ∀ (A : Type) [Group A] (ρ : A →* G), Surjective ρ → ρ.ker ≤ center A →
    ∃! f : V →* A, ∀ x, ρ (f x) = π x

variable [Group.IsPerfect V]

theorem centralComposite (π : V →* G) (β : E →* V)
    (hc : π.ker ≤ center V) (onto : Surjective β) (he : β.ker ≤ center E) :
    (π.comp β).ker ≤ center E := by
  intro r hr
  have hr' : β r ∈ center V := hc hr
  obtain ⟨u, hu⟩ := onto.hasRightInverse
  have lifts := UniformSection.cross he (.id V) u hu r
    (fun x => (UniformSection.cent hr' x).symm)
  refine mem_center_iff.mpr fun y => ?_
  have z : (u (β y))⁻¹ * y ∈ center E := he (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hu (β y), inv_mul_cancel])
  simpa using ((lifts (β y)).mul_left (UniformSection.cent z r)).eq

theorem everyExtension (π : V →* G) (onto : Surjective π) (hc : π.ker ≤ center V)
    (univ : Universal π) (β : E →* V) (surj : Surjective β) (he : β.ker ≤ center E) :
    ∃ t : V →* E, ∀ x, β (t x) = x := by
  obtain ⟨f,hf,-⟩ := univ E (π.comp β) (onto.comp surj) (centralComposite π β hc surj he)
  have u := univ V π onto hc
  have eq : β.comp f = MonoidHom.id V := u.unique hf (fun _ => rfl)
  exact ⟨f,fun x => DFunLike.congr_fun eq x⟩

theorem extendSection (ρ : L →* V × Multiplicative ℤ)
    (onto : Surjective ρ) (hc : ρ.ker ≤ center L)
    (s : V →* L) (hs : ∀ x, ρ (s x) = (x,1)) :
    ∃ t : V × Multiplicative ℤ →* L, ∀ x, ρ (t x) = x := by
  obtain ⟨z,hz⟩ := onto (1, .ofAdd 1)
  have hz' := UniformSection.cross hc (.inl V _) s hs z (fun x => by
    rw [hz]
    change (x, (1 : Multiplicative ℤ)) * _ = _ * (x, 1)
    simp)
  let t : V × Multiplicative ℤ →* L := .mk' (fun x => s x.1 * z ^ x.2.toAdd)
    (fun x y => by
      rw [Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_mul, zpow_add]
      exact ((hz' y.1).zpow_right x.2.toAdd).mul_mul_mul_comm _ _)
  refine ⟨t, fun x => ?_⟩
  change ρ (s x.1 * z ^ x.2.toAdd) = x
  rw [map_mul, hs, map_zpow, hz]
  apply Prod.ext
  · simp
  · apply Multiplicative.toAdd.injective
    simp

theorem productSplits (π : V →* G) (onto : Surjective π) (hc : π.ker ≤ center V)
    (univ : Universal π) (ρ : L →* V × Multiplicative ℤ)
    (surj : Surjective ρ) (he : ρ.ker ≤ center L) :
    ∃ t : V × Multiplicative ℤ →* L, ∀ x, ρ (t x) = x := by
  let A := ((MonoidHom.snd V (Multiplicative ℤ)).comp ρ).ker
  let β := ((MonoidHom.fst V (Multiplicative ℤ)).comp ρ).comp A.subtype
  have snd (x : A) : (ρ x.1).2 = 1 := x.2
  have surj' : Surjective β := by
    intro v
    obtain ⟨x,hx⟩ := surj (v,1)
    exact ⟨⟨x,show (ρ x).2 = 1 from congrArg Prod.snd hx⟩,congrArg Prod.fst hx⟩
  have cent : β.ker ≤ center A := by
    intro x hx
    have m : ρ x.1 = 1 := Prod.ext (show (ρ x.1).1 = 1 from hx) (snd x)
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp (he m) y.1)
  obtain ⟨t,ht⟩ := everyExtension π onto hc univ β surj' cent
  exact extendSection ρ surj he (A.subtype.comp t)
    (fun x => Prod.ext (show (ρ (t x).1).1 = x from ht x) (snd (t x)))

#print axioms productSplits
#print axioms character
#print axioms centralComposite
#print axioms everyExtension
#print axioms extendSection

end Recheck189
