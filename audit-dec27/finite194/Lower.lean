import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.Abel

/- The relators are in precisely the order of RelationGap.Definitions.Groups.
   Work with a group carrying these five equations, without any hypothesis
   on a normal form or on the order of a vertex subgroup. -/
namespace WallAudit.Lower

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
  {a b u v t : G}

structure Relations (a b u v t : G) : Prop where
  first : a * b * a = b * a * b
  second : u * v * u = v * u * v
  join : u = a * b⁻¹
  stable : t * a * t⁻¹ = (u * v)^3
  invol : a^2 = 1

private lemma moveNat (g : G) (n : ℕ) (x : M) : g • n • x = n • g • x :=
  map_nsmul (DistribMulAction.toAddEquiv M g) _ _

def T (A : ℕ) (a : G) : M →+ M :=
  AddMonoidHom.id M + A • (AddMonoidHom.id M - (DistribMulAction.toAddEquiv M a).toAddMonoidHom)

theorem T_apply (A : ℕ) (a : G) (x : M) : T A a x = x + A • (x - a • x) := rfl

private lemma twice {a : G} (h : a^2 = 1) (x : M) : a • a • x = x := by
  rw [← mul_smul, ← pow_two, h, one_smul]

/-- Two integer operator identities. The coefficient p can be composite. -/
theorem identities (ha : a^2 = 1) (A : ℕ) (x : M) :
    T A a x - a • T A a x = (2*A+1) • (x - a • x) ∧
    T A a (x + A • (x + a • x)) = (2*A+1) • x := by
  constructor
  · rw [T_apply, smul_add a, moveNat, smul_sub a, twice ha, two_mul, add_nsmul, add_nsmul,
        one_nsmul, nsmul_sub, nsmul_sub]
    abel
  · rw [T_apply, smul_add a, moveNat, smul_add a, twice ha, add_comm (a • x) x,
        add_sub_add_right_eq_sub, two_mul, add_nsmul, add_nsmul, one_nsmul,
        nsmul_add, nsmul_sub]
    abel

/-- Image membership is exactly the fixed-class test modulo pM. -/
theorem image_iff (ha : a^2 = 1) (A : ℕ) (x : M) :
    (∃ y, T A a y = x) ↔ ∃ y, (2*A+1) • y = x - a • x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y - a • y, (identities ha A y).1.symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨x - (A • y + A • (A • y + a • A • y)), ?_⟩
    rw [map_sub, (identities ha A (A • y)).2, T_apply, smul_comm (2*A+1) A y, hy,
        add_sub_cancel_right]

private lemma conjugate_pow {g h s : G} (e : s * g = h * s) (n : ℕ) (p : g^n = 1) :
    h^n = 1 := by
  have hh : h = s * g * s⁻¹ := by rw [e, mul_inv_cancel_right]
  rw [hh, conj_pow, p, mul_one, mul_inv_cancel]

namespace Relations

theorem powers (R : Relations a b u v t) :
    b^2 = 1 ∧ u^3 = 1 ∧ v^3 = 1 ∧ ((u*v)^3)^2 = 1 := by
  have ea : (a * b) * a = b * (a * b) := by rw [R.first, mul_assoc]
  have eu : (u * v) * u = v * (u * v) := by rw [R.second, mul_assoc]
  have eb := conjugate_pow ea 2 R.invol
  have eb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right ((pow_two b).symm.trans eb)
  have bb : b*b = 1 := (pow_two b).symm.trans eb
  have aa : a*a = 1 := (pow_two a).symm.trans R.invol
  have eu3 : u^3 = 1 := by
    calc
      u^3 = (a*b*a)*(b*a*b) := by simp [R.join, eb', pow_succ, mul_assoc]
      _ = (b*a*b)*(b*a*b) := by rw [R.first]
      _ = b*a*(b*b)*a*b := by simp [mul_assoc]
      _ = 1 := by rw [bb, mul_one, mul_assoc b, aa, mul_one, bb]
  have et : t*a = (u*v)^3*t := by rw [← R.stable, inv_mul_cancel_right]
  exact ⟨eb, eu3, conjugate_pow eu 3 eu3, conjugate_pow et 2 R.invol⟩

theorem central (R : Relations a b u v t) :
    (u*v)^3 * u = u * (u*v)^3 ∧ (u*v)^3 * v = v * (u*v)^3 := by
  let d := u*v*u
  have du : d*u = v*d := by
    change u*v*u*u = v*(u*v*u)
    calc
      _ = v*u*v*u := congrArg (· * u) R.second
      _ = _ := by simp [mul_assoc]
  have dv : d*v = u*d := by
    change u*v*u*v = u*(u*v*u)
    calc
      _ = u*(v*u*v) := by simp [mul_assoc]
      _ = _ := by rw [← R.second]
  have zz : (u*v)^3 = d*d := by
    change (u*v)^3 = (u*v*u)*(u*v*u)
    calc
      _ = (u*v*u)*(v*u*v) := by simp [pow_succ, mul_assoc]
      _ = _ := by rw [← R.second]
  rw [zz]
  constructor
  · rw [mul_assoc, du, ← mul_assoc, dv, mul_assoc]
  · rw [mul_assoc, dv, ← mul_assoc, du, mul_assoc]

end Relations

private theorem slide {g h s : G} (e : s*g=h*s) (F : M → M)
    (hF : ∀ x, F (s • x) = s • F x) (E : ∀ x, g • x = F x) : ∀ x, h • x = F x := by
  intro x
  obtain ⟨y, rfl⟩ := MulAction.surjective s x
  rw [← mul_smul, ← e, mul_smul, E, hF]

theorem signs (R : Relations a b u v t) (x : M) (hx : a • x ≠ x) :
    (∃ w : M, w ≠ 0 ∧ (u*v)^3 • w = -w) ∧
    (∃ e : M, e ≠ 0 ∧ (u*v)^3 • e = e) := by
  let z := (u*v)^3
  have zz : z^2 = 1 := R.powers.2.2.2
  have et : t*a = z*t := by unfold z; rw [← R.stable, inv_mul_cancel_right]
  have moved : z • (t • x) ≠ t • x := by
    rw [← mul_smul, ← et, mul_smul]
    exact fun h => hx (smul_left_cancel t h)
  refine ⟨⟨z • (t • x) - t • x, sub_ne_zero.mpr moved, ?_⟩, ?_⟩
  · change z • (z • (t • x) - t • x) = _
    rw [smul_sub, twice zz, neg_sub]
  · by_contra h
    have ez (y : M) : z • y = -y := by
      apply eq_neg_of_add_eq_zero_left
      by_contra hh
      apply h
      refine ⟨z • y + y, hh, ?_⟩
      change z • (z • y + y) = _
      rw [smul_add, twice zz, add_comm]
    have ea (y : M) : a • y = -y := by
      apply smul_left_cancel t
      rw [← mul_smul, et, mul_smul, ez, smul_neg]
    have eb : ∀ y : M, b • y = -y :=
      slide (show (a*b)*a = b*(a*b) by rw [R.first, mul_assoc])
        (fun y : M => -y) (fun y => (smul_neg (a*b) y).symm) ea
    have eu (y : M) : u • y = y := by
      rw [R.join, mul_smul, ea, inv_eq_of_mul_eq_one_right
        ((pow_two b).symm.trans R.powers.1), eb, neg_neg]
    have ev : ∀ y : M, v • y = y :=
      slide (show (u*v)*u = v*(u*v) by rw [R.second, mul_assoc])
        (fun y : M => y) (fun _ => rfl) eu
    apply moved
    simp [z, pow_succ, mul_smul, eu, ev]

section Residues

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) M]

private lemma scale (g : G) (c : ZMod p) (w : M) : g • c • w = c • g • w :=
  ZMod.map_smul (DistribMulAction.toAddEquiv M g) _ _

private lemma noTwos (hp : 2 < p) (x : M) (h : x = -x) : x = 0 := by
  have nz : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hav : (↑(2 : ℕ) : ZMod p) = 0 := by simpa using h2
    have le := Nat.le_of_dvd (show 0 < 2 by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp hav)
    exact (not_le.mpr hp) le
  have eq : (2 : ZMod p) • x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp eq).resolve_left nz

private lemma cube {g : G} (hg : g^3 = 1) {w : M} (hw : w ≠ 0)
    {r : ZMod p} (hr : g • w = r • w) : r^3 = 1 := by
  apply smul_left_injective (ZMod p) hw
  calc
    r^3 • w = g^3 • w := by simp [pow_succ, mul_smul, hr, scale]
    _ = (1 : ZMod p) • w := by rw [hg, one_smul, one_smul]

theorem negative_pair (R : Relations a b u v t) (hp : 2 < p)
    {w : M} (hw : w ≠ 0) (hz : (u*v)^3 • w = -w) :
    ∃ y : M, (u*v)^3 • y = -y ∧ ¬ ∃ c : ZMod p, y = c • w := by
  by_contra h
  have each (g : G) (hg : (u*v)^3*g = g*(u*v)^3) : ∃ c : ZMod p, g • w = c • w := by
    by_contra hh
    exact h ⟨g • w, by rw [← mul_smul, hg, mul_smul, hz, smul_neg], hh⟩
  obtain ⟨r, hr⟩ := each u R.central.1
  obtain ⟨s, hs⟩ := each v R.central.2
  have cr := cube R.powers.2.1 hw hr
  have cs := cube R.powers.2.2.1 hw hs
  have he : (u*v) • w = (s*r) • w := by rw [mul_smul, hs, scale, hr, mul_smul]
  have e : (u*v)^3 • w = w := by
    calc
      _ = (s*r)^3 • w := by simp only [pow_succ, pow_zero, one_mul, mul_smul, scale, he]
      _ = w := by rw [mul_pow, cs, cr, one_mul, one_smul]
  exact hw (noTwos hp w (e.symm.trans hz))

private theorem pair_independent {w y : M} (hw : w ≠ 0)
    (hy : ¬ ∃ c : ZMod p, y = c • w)
    {r s r' s' : ZMod p} (h : r • w + s • y = r' • w + s' • y) :
    r = r' ∧ s = s' := by
  have eq : (s-s') • y = (r'-r) • w := by
    rw [sub_smul, sub_smul]
    calc
      _ = (r • w + s • y) - r • w - s' • y := by abel
      _ = _ := by rw [h]; abel
  have hs : s = s' := by
    by_contra hh
    apply hy
    refine ⟨(s-s')⁻¹ * (r'-r), ?_⟩
    rw [mul_smul, ← eq, inv_smul_smul₀ (sub_ne_zero.mpr hh)]
  rw [hs] at h
  exact ⟨smul_left_injective (ZMod p) hw (add_right_cancel h), hs⟩

/-- Three freely chosen coordinates, two with negative sign, one with positive sign. -/
theorem three (R : Relations a b u v t) (hp : 2 < p) {x : M} (hx : a • x ≠ x) :
    ∃ f : (ZMod p × ZMod p × ZMod p) → M, Function.Injective f ∧
      (∀ r s c, (u*v)^3 • f (r,s,c) = f (-r,-s,c)) ∧
      ∀ r s, (u*v)^3 • f (r,s,0) = -f (r,s,0) := by
  obtain ⟨⟨w, hw, zw⟩, ⟨e, he, ze⟩⟩ := signs R x hx
  obtain ⟨y, zy, hy⟩ := negative_pair R hp hw zw
  let f : (ZMod p × ZMod p × ZMod p) → M := fun q => q.1 • w + q.2.1 • y + q.2.2 • e
  have project (r s c : ZMod p) :
      f (r,s,c) + (u*v)^3 • f (r,s,c) = c • e + c • e := by
    simp only [f, smul_add, scale, zw, zy, ze, smul_neg]
    abel
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro ⟨r,s,c⟩ ⟨r',s',c'⟩ h
    have hc : c • e = c' • e := by
      have double := project r s c
      rw [h, project] at double
      apply sub_eq_zero.mp
      apply noTwos hp
      apply eq_neg_of_add_eq_zero_left
      calc
        _ = (c • e + c • e) - (c' • e + c' • e) := by abel
        _ = 0 := sub_eq_zero.mpr double.symm
    have cc := smul_left_injective (ZMod p) he hc
    change r • w + s • y + c • e = r' • w + s' • y + c' • e at h
    rw [hc] at h
    obtain ⟨hr, hs⟩ := pair_independent hw hy (add_right_cancel h)
    rw [hr, hs, cc]
  · intro r s c
    simp only [f, smul_add, scale, zw, zy, ze, smul_neg, neg_smul]
  · intro r s
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm, project, zero_smul, add_zero]

theorem at_least_cube [Finite M] (R : Relations a b u v t) (hp : 2 < p)
    {x : M} (hx : a • x ≠ x) : p^3 ≤ Nat.card M := by
  obtain ⟨f,hf,_⟩ := three R hp hx
  simpa [Nat.card_prod, Nat.card_zmod, pow_succ, Nat.mul_assoc] using
    Nat.card_le_card_of_injective f hf

end Residues

/-- Additive subgroup pM. -/
def multiples (p : ℕ) (M : Type*) [AddCommGroup M] : AddSubgroup M where
  carrier := {x | ∃ y, p • y = x}
  zero_mem' := ⟨0, nsmul_zero p⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y, nsmul_add x y p⟩
  neg_mem' := by
    rintro _ ⟨x,rfl⟩
    exact ⟨-x, smul_neg p x⟩

private def quotAction (p : ℕ) (g : G) : M ⧸ multiples p M →+ M ⧸ multiples p M :=
  QuotientAddGroup.map _ _ (DistribMulAction.toAddEquiv M g).toAddMonoidHom (by
    rintro _ ⟨x,rfl⟩
    exact ⟨g • x, (moveNat g p x).symm⟩)

private abbrev onQuotient (G : Type*) [Group G] (p : ℕ) (M : Type*) [AddCommGroup M]
    [DistribMulAction G M] : DistribMulAction G (M ⧸ multiples p M) where
  smul g := quotAction p g
  one_smul q := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    exact congrArg (QuotientAddGroup.mk' _) (one_smul G x)
  mul_smul g h q := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    exact congrArg (QuotientAddGroup.mk' _) (mul_smul g h x)
  smul_zero g := map_zero (quotAction p g)
  smul_add g x y := map_add (quotAction p g) x y

/-- Any finite local system detecting the modified coefficient has order at least p³,
    and the nonzero additive cokernel has order at least p². -/
theorem finite_lower [Finite M] (R : Relations a b u v t) {A : ℕ}
    (prime : (2*A+1).Prime) (obstruction : ¬ Function.Surjective (T A a (M := M))) :
    (2*A+1)^3 ≤ Nat.card M ∧ (2*A+1)^2 ≤ Nat.card (M ⧸ (T A a (M := M)).range) := by
  let p := 2*A+1
  let : Fact p.Prime := ⟨prime⟩
  let : Module (ZMod p) (M ⧸ multiples p M) :=
    QuotientAddGroup.zmodModule (fun x => ⟨x, rfl⟩)
  let : DistribMulAction G (M ⧸ multiples p M) := onQuotient G p M
  have hp : 2 < p := by
    have := prime.two_le
    unfold p
    omega
  obtain ⟨x,hx⟩ := not_forall.mp obstruction
  have moved : a • QuotientAddGroup.mk' (multiples p M) x ≠
      QuotientAddGroup.mk' (multiples p M) x := by
    intro h
    apply hx
    apply (image_iff R.invol A x).mpr
    have he : (↑x : M ⧸ multiples p M) = ↑(a • x) := h.symm
    exact QuotientAddGroup.eq_iff_sub_mem.mp he
  constructor
  · exact (at_least_cube R hp moved).trans (Nat.card_le_card_of_surjective _
      (QuotientAddGroup.mk'_surjective (multiples p M)))
  obtain ⟨f,hf,_,neg⟩ := three R hp moved
  let q := QuotientAddGroup.mk' (multiples p M)
  have lift (i : ZMod p × ZMod p) : ∃ y, q y = t⁻¹ • f (i.1,i.2,0) :=
    QuotientAddGroup.mk'_surjective _ _
  choose s hs using lift
  have minus (i : ZMod p × ZMod p) : a • q (s i) = -q (s i) := by
    apply smul_left_cancel t
    rw [hs, ← mul_smul t a, ← mul_smul, R.stable, neg, smul_neg, smul_inv_smul]
  let g (i : ZMod p × ZMod p) := QuotientAddGroup.mk' (T A a (M := M)).range (s i)
  have inj : Function.Injective g := by
    intro i j h
    have hm : s i - s j ∈ (T A a (M := M)).range := QuotientAddGroup.eq_iff_sub_mem.mp h
    have fix : q (s i - s j) = a • q (s i - s j) := by
      have eq : (↑(s i - s j) : M ⧸ multiples p M) = ↑(a • (s i - s j)) :=
        QuotientAddGroup.eq_iff_sub_mem.mpr ((image_iff R.invol A _).mp hm)
      exact eq
    rw [map_sub, smul_sub, minus, minus, neg_sub_neg, ← neg_sub (q (s i)) (q (s j))] at fix
    have eq := sub_eq_zero.mp (noTwos hp _ fix)
    rw [hs, hs] at eq
    have e := hf (smul_left_cancel (t⁻¹) eq)
    exact congrArg (fun r : ZMod p × ZMod p × ZMod p => (r.1,r.2.1)) e
  simpa [pow_two, Nat.card_prod, Nat.card_zmod] using Nat.card_le_card_of_injective g inj

#print axioms T_apply
#print axioms identities
#print axioms image_iff
#print axioms Relations.powers
#print axioms Relations.central
#print axioms signs
#print axioms negative_pair
#print axioms three
#print axioms at_least_cube
#print axioms finite_lower

end WallAudit.Lower
