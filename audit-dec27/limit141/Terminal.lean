import Glue
import TractableCSP.AffineCase

/-!
Large omitted primes in the affine branch of Note 141.
We use the source's actual permutation group on A, without identifying
A with the quotient S or giving A a vector space structure.
-/

noncomputable section
namespace TractableCSP.BinaryLimit
open AffineCase Classical

variable {ℓ p : ℕ} {S B : Type} [Alg ℓ S] [AddCommGroup S] [Alg ℓ B] [Finite B]

open Pointwise in
/-- The stabilizer of a closed subset acts transitively on it. -/
theorem size_power (affine : IsAffine p S) (inv : Invertibility S B)
    {m : Term ℓ (Fin 3)} (law : IsMaltsev m S B)
    {C : Set B} (closed : Closed C) (hne : C.Nonempty) :
    ∃ j : ℕ, C.ncard = p ^ j := by
  have := Fact.mk affine.prime
  obtain ⟨a, ha⟩ := hne
  let H := MulAction.stabilizer (translations S B) C
  have isP : IsPGroup p H := (isPGroup_translations affine inv law).to_subgroup H
  have orbit : MulAction.orbit H a = C := by
    ext b
    constructor
    · rintro ⟨g, rfl⟩
      exact (MulAction.mem_stabilizer_set' (Set.toFinite C)).1 g.property ha
    · intro hb
      obtain ⟨g, hg⟩ := exists_translation inv law a b
      have preserves : g ∈ H := by
        refine (MulAction.mem_stabilizer_set' (Set.toFinite C)).2 ?_
        intro x hx
        change g.val x ∈ C
        rw [hg]
        refine closed.realize m ?_
        intro i
        fin_cases i
        exacts [hx, ha, hb]
      refine ⟨⟨g, preserves⟩, ?_⟩
      change g.val a = b
      rw [hg, law.cancels]
  obtain ⟨j, hj⟩ := isP.card_orbit a
  exact ⟨j, by rwa [orbit, Nat.card_coe_set_eq] at hj⟩

/-- With fewer than p² values every proper nonempty closed subset is a singleton. -/
theorem simple_closed (affine : IsAffine p S) (inv : Invertibility S B)
    {m : Term ℓ (Fin 3)} (law : IsMaltsev m S B) (bound : Nat.card B < p ^ 2)
    (C : Set B) (closed : Closed C) (hne : C.Nonempty) :
    C.Subsingleton ∨ C = Set.univ := by
  refine or_iff_not_imp_right.mpr fun proper => ?_
  obtain ⟨n, hn⟩ := size_power affine inv law (C := (Set.univ : Set B))
    (fun _ _ => trivial) ⟨hne.some, trivial⟩
  rw [Set.ncard_univ] at hn
  have n_small : n ≤ 1 := by
    by_contra! big
    rw [hn] at bound
    exact (not_le_of_gt bound) (Nat.pow_le_pow_right affine.prime.pos big)
  have le : Nat.card B ≤ p := by
    rw [hn]
    exact (Nat.pow_le_pow_right affine.prime.pos n_small).trans_eq (pow_one p)
  obtain ⟨j, hj⟩ := size_power affine inv law closed hne
  have less := (Set.ncard_lt_card proper).trans_le le
  have zero : j = 0 := by
    by_contra pos
    rw [hj] at less
    exact (not_le_of_gt less) (Nat.le_self_pow pos p)
  exact Set.ncard_le_one_iff_subsingleton.mp (by rw [hj, zero, pow_zero])

/-- The original affine premise and a subdirect family suffice in the
binary case if the omitted prime is larger than the square root. -/
theorem omitted {d b r k : ℕ} {V : Type} {A : V → Type} [∀ v, Alg ℓ (A v)]
    [Finite V] [∀ v, Finite (A v)] (binary : r ≤ 2)
    (small : ∀ v, Nat.card (A v) ≤ d) (affine : IsAffine p S) (large : d < p ^ 2)
    (inv : ∀ v, Invertibility S (A v)) {I : Multisorted r A} {Z : Family A}
    (family : StableFor b k I Z) (sd : Subdirect Z) (level : 3 ≤ k) : I.Solvable := by
  obtain ⟨m, law⟩ := exists_maltsev affine d
  exact glue binary family sd level fun v =>
    simple_closed affine (inv v) (law (A v) (small v) (inv v)) ((small v).trans_lt large)

#print axioms size_power
#print axioms simple_closed
#print axioms omitted

end TractableCSP.BinaryLimit
