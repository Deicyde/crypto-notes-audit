import Lower
import Representation

/-! Both extremal cardinalities for the group in the five-relator presentation.
The second coordinate uses the additive cokernel of the changed coefficient. -/
noncomputable section

namespace WallAudit.Join
open RelationGap Lower

/-- Verify the input to the abstract bound inside the actual quotient. -/
theorem relators : Relations (F.a : G) (F.b : G) (F.u : G) (F.v : G) (F.t : G) := by
  let q := QuotientGroup.mk' R
  have eq (i : Fin 5) : q (relator i) = 1 :=
    PresentedGroup.one_of_mem (rels := Set.range relator) ⟨i,rfl⟩
  constructor
  · have e := eq 0
    change q (F.a * F.b * F.a * (F.b * F.a * F.b)⁻¹) = 1 at e
    simp only [map_mul, map_inv, mul_inv_eq_one] at e
    exact e
  · have e := eq 1
    change q (F.u * F.v * F.u * (F.v * F.u * F.v)⁻¹) = 1 at e
    simp only [map_mul, map_inv, mul_inv_eq_one] at e
    exact e
  · have e := eq 2
    change q (F.u * (F.a * F.b⁻¹)⁻¹) = 1 at e
    simp only [map_mul, map_inv, mul_inv_eq_one] at e
    exact e
  · have e := eq 3
    change q (F.t * F.a * F.t⁻¹ * ((F.u * F.v)^3)⁻¹) = 1 at e
    simp only [map_mul, map_inv, map_pow, mul_inv_eq_one] at e
    exact e
  · have e := eq 4
    change q (F.a^2) = 1 at e
    rw [map_pow] at e
    exact e

variable {m p : ℕ}

/-- For any finite additive G-module, even outside the universe used by the paper. -/
theorem bounds {M : Type*} [AddCommGroup M] [DistribMulAction G M] [Finite M]
    (prime : p.Prime) (hp : p = 2*m+1)
    (detected : ¬ Function.Surjective (T m (F.a : G) (M := M))) :
    p^3 ≤ Nat.card M ∧ p^2 ≤ Nat.card (M ⧸ (T m (F.a : G) (M := M)).range) := by
  subst p
  exact finite_lower relators prime detected

/-- The same universe and additive-action hypotheses as the local systems in the note. -/
def attainable (m : ℕ) : Set (ℕ × ℕ) :=
  {z | ∃ (M : Type) (_ : AddCommGroup M) (_ : DistribMulAction G M),
    Finite M ∧ ¬ Function.Surjective (T m (F.a : G) (M := M)) ∧
    z = (Nat.card M, Nat.card (M ⧸ (T m (F.a : G) (M := M)).range))}

private abbrev action {K : Type} [Field K] (φ : G →* Detect194.Aut K) :
    DistribMulAction G (Detect194.Vec K) where
  smul g x := φ g x
  one_smul x := by
    change φ 1 x = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    change φ (g*h) x = φ g (φ h x)
    rw [map_mul]
    rfl
  smul_add g x y := map_add (φ g) x y
  smul_zero g := map_zero (φ g)

/-- A single coefficient system attains the minimum in both coordinates.
The order on pairs is the coordinatewise order. -/
theorem least (prime : p.Prime) (hp : p = 2*m+1) :
    IsLeast (attainable m) (p^3,p^2) := by
  constructor
  · let : Fact p.Prime := ⟨prime⟩
    obtain ⟨φ,_,det,card⟩ := Detect194.exact_cost hp
    let M := Detect194.Vec (ZMod p)
    let act := action φ
    have same : T m (F.a : G) (M := M) = Detect194.C m φ := by
      exact AddMonoidHom.ext (fun _ => rfl)
    refine ⟨M, inferInstance, act, inferInstance, ?_, ?_⟩
    · rw [same]
      exact det
    · rw [same, card, Nat.card_eq_fintype_card, Detect194.size]
  · rintro _ ⟨M, add, act, fin, h, rfl⟩
    exact bounds prime hp h

#print axioms relators
#print axioms bounds
#print axioms least

end WallAudit.Join
