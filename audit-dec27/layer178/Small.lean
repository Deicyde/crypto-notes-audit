import GraphIsomorphism.Groups.Gamma

noncomputable section
namespace GraphIsomorphism.Degree.Audit
open Equiv

variable {U : Type} [Fintype U]

theorem two : InGamma 2 (Perm U) ↔ Fintype.card U ≤ 2 := by
  classical
  constructor
  · intro ok
    by_contra! big
    have dvd : 3^1 ∣ Nat.card (Perm U) := by
      rw [pow_one,Nat.card_perm,Nat.card_eq_fintype_card,Nat.prime_three.dvd_factorial]
      exact big
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨A,size⟩ := Sylow.exists_subgroup_card_pow_prime 3 dvd
    have : IsSimpleGroup A := isSimpleGroup_of_prime_card (p := 3) (by simpa using size)
    have div := (ok.isSection (isSection_subgroup A)).card_dvd
    rw [size,Nat.card_perm,Nat.card_fin] at div
    exact (by decide : ¬3^1 ∣ Nat.factorial 2) div
  · intro small
    exact inGamma_of_sections fun _ _ _ h =>
      h.trans (isSection_perm (by rw [Nat.card_eq_fintype_card]; exact small))

/-- Every simple section of S4 is commutative, with prime order
dividing 4!, so it acts faithfully on at most three points. -/
theorem four_works (small : Fintype.card U ≤ 4) : InGamma 3 (Perm U) := by
  have fit : Nat.card U ≤ 4 := by rwa [Nat.card_eq_fintype_card]
  have : Group.IsSolvable (Perm U) := Perm.isSolvable fit
  refine inGamma_of_sections fun T _ _ s => ?_
  have solv : Group.IsSolvable T := by
    obtain ⟨H,ψ,sur⟩ := s
    exact Group.isSolvable_of_surjective sur
  have : IsMulCommutative T := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr solv⟩⟩
  have prime : (Nat.card T).Prime := IsSimpleGroup.prime_card
  have : Finite T := Nat.finite_of_card_ne_zero prime.ne_zero
  have dvd := s.card_dvd
  rw [Nat.card_perm] at dvd
  have le := (prime.dvd_factorial.mp dvd).trans fit
  have ne : Nat.card T ≠ 4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ prime)
  have regular : IsSection T (Perm T) := by
    refine IsSection.of_injective (MulAction.toPermHom T T) fun a b eq => ?_
    have h : a * 1 = b * 1 := Equiv.congr_fun eq (1 : T)
    simpa using h
  exact regular.trans (isSection_perm (by omega))

theorem three [DecidableEq U] : InGamma 3 (Perm U) ↔ Fintype.card U ≤ 4 := by
  refine ⟨fun h => ?_,four_works⟩
  exact (isSection_subgroup (alternatingGroup U)).card_le_thickness.trans h.thickness_le

#print axioms two
#print axioms four_works
#print axioms three
end GraphIsomorphism.Degree.Audit
