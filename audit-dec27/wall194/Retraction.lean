import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs

/- An algebraic check of the bridge between the two formulations of Lemma 4.1.
   PairInput packages the relative acyclicity and degreewise filling conditions
   in the pinned note, with ambient space the entire universal cover. -/
namespace WallAudit

universe u v w

private def difference {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f g : X →+ Y) : X →+ Y where
  toFun x := f x - g x
  map_zero' := by simp
  map_add' x y := by rw [map_add, map_add, add_sub_add_comm]

structure PairInput (G : Type u) [Group G] (C : ℕ → Type v)
    [∀ n, AddCommGroup (C n)] [∀ n, DistribMulAction G (C n)] where
  A : ∀ n, AddSubgroup (C n)
  d : ∀ n, C (n+1) →+ C n
  D : ∀ n, C n →+ C (n+1)
  dd : ∀ n x, d n (d (n+1) x) = 0
  subcomplex : ∀ n x, x ∈ A (n+1) → d n x ∈ A n
  d_equiv : ∀ n (g : G) x, d n (g • x) = g • d n x
  acyclic_zero : ∀ x, ∃ y, x - d 0 y ∈ A 0
  acyclic_succ : ∀ n x, d n x ∈ A n → ∃ y, x - d (n+1) y ∈ A (n+1)
  D_equiv : ∀ n (g : G) x, D n (g • x) = g • D n x
  kill : ∀ n x, x ∈ A n → D n x = 0
  fills : ∀ n y, d n y - d n (D n (d n y)) ∈ A n

namespace PairInput
variable {G : Type u} [Group G] {C : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, DistribMulAction G (C n)] (K : PairInput G C)

def close : ∀ n, C n →+ C n
  | 0 => .id _
  | n+1 => difference (.id _) ((K.D n).comp (K.d n))

def H (n : ℕ) : C n →+ C (n+1) := (K.D n).comp (K.close n)
def P (n : ℕ) : C n →+ C n := difference (K.close n) ((K.d n).comp (K.H n))

theorem close_zero (x : C 0) : K.close 0 x = x := rfl
theorem close_succ (n : ℕ) (x : C (n+1)) :
    K.close (n+1) x = x - K.D n (K.d n x) := rfl

theorem H_apply (n : ℕ) (x : C n) : K.H n x = K.D n (K.close n x) := rfl
theorem P_apply (n : ℕ) (x : C n) : K.P n x = K.close n x - K.d n (K.H n x) := rfl

theorem P_mem (n : ℕ) (x : C n) : K.P n x ∈ K.A n := by
  have cyc : ∃ y, K.close n x - K.d n y ∈ K.A n := by
    cases n with
    | zero => exact K.acyclic_zero x
    | succ i =>
      apply K.acyclic_succ
      rw [K.close_succ, map_sub]
      exact K.fills i x
  obtain ⟨y, hy⟩ := cyc
  have hd := K.kill n _ hy
  rw [map_sub, sub_eq_zero] at hd
  rw [K.P_apply, K.H_apply, hd]
  simpa only [sub_add_sub_cancel] using (K.A n).add_mem hy (K.fills n y)

theorem on_subcomplex (n : ℕ) (x : C n) (hx : x ∈ K.A n) :
    K.P n x = x ∧ K.H n x = 0 := by
  have hz : K.close n x = x := by
    cases n with
    | zero => rfl
    | succ i => rw [K.close_succ, K.kill i _ (K.subcomplex i x hx), sub_zero]
  rw [K.P_apply, K.H_apply, hz, K.kill n x hx, map_zero, sub_zero]
  exact ⟨rfl, rfl⟩

theorem close_d (n : ℕ) (x : C (n+1)) : K.close n (K.d n x) = K.d n x := by
  cases n with
  | zero => rfl
  | succ i => rw [K.close_succ, K.dd, map_zero, sub_zero]

theorem Hd (n : ℕ) (x : C (n+1)) : K.H n (K.d n x) = K.D n (K.d n x) := by
  rw [K.H_apply, K.close_d]

theorem chain_map (n : ℕ) (x : C (n+1)) :
    K.d n (K.P (n+1) x) = K.P n (K.d n x) := by
  rw [K.P_apply, map_sub, K.dd, sub_zero, K.close_succ, map_sub,
    K.P_apply, K.close_d, K.Hd]

theorem homotopy_zero (x : C 0) : K.P 0 x = x - K.d 0 (K.H 0 x) := rfl

theorem homotopy_succ (n : ℕ) (x : C (n+1)) :
    K.P (n+1) x = x - K.H n (K.d n x) - K.d (n+1) (K.H (n+1) x) := by
  rw [K.P_apply, K.close_succ, K.Hd]

theorem normalized (n : ℕ) (x : C n) :
    K.P n (K.P n x) = K.P n x ∧ K.H n (K.P n x) = 0 ∧
    K.H (n+1) (K.H n x) = 0 ∧ K.P (n+1) (K.H n x) = 0 := by
  have a := K.on_subcomplex n _ (K.P_mem n x)
  have hz : K.close (n+1) (K.H n x) = 0 := by
    have eq := K.kill n _ (K.P_mem n x)
    rw [K.P_apply, map_sub] at eq
    rw [K.close_succ]
    exact eq
  have hh : K.H (n+1) (K.H n x) = 0 := by rw [K.H_apply, hz, map_zero]
  refine ⟨a.1, a.2, hh, ?_⟩
  rw [K.P_apply, hz, hh, map_zero, sub_zero]

theorem close_action (n : ℕ) (g : G) (x : C n) :
    K.close n (g • x) = g • K.close n x := by
  cases n with
  | zero => rfl
  | succ i => rw [K.close_succ, K.d_equiv, K.D_equiv, K.close_succ, smul_sub]

theorem H_action (n : ℕ) (g : G) (x : C n) : K.H n (g • x) = g • K.H n x := by
  rw [K.H_apply, K.close_action, K.D_equiv, K.H_apply]

theorem P_action (n : ℕ) (g : G) (x : C n) : K.P n (g • x) = g • K.P n x := by
  rw [K.P_apply, K.close_action, K.H_action, K.d_equiv, K.P_apply, smul_sub]

theorem relative_cochains {M : Type w} [AddCommGroup M] [DistribMulAction G M]
    (n : ℕ) (φ : C (n+1) →+ M)
    (equiv : ∀ (g : G) x, φ (g • x) = g • φ x)
    (vanish : ∀ x ∈ K.A (n+1), φ x = 0)
    (closed : ∀ y, φ (K.d (n+1) y) = 0) :
    ∃ ψ : C n →+ M, (∀ (g : G) z, ψ (g • z) = g • ψ z) ∧
      (∀ z ∈ K.A n, ψ z = 0) ∧ ∀ z, φ z = ψ (K.d n z) := by
  refine ⟨φ.comp (K.H n), fun g z => ?_, fun z hz => ?_, fun z => ?_⟩
  · rw [AddMonoidHom.comp_apply, K.H_action, equiv, AddMonoidHom.comp_apply]
  · rw [AddMonoidHom.comp_apply, (K.on_subcomplex n z hz).2, map_zero]
  · have h := vanish _ (K.P_mem (n+1) z)
    rw [K.homotopy_succ, map_sub, map_sub, closed, sub_zero, sub_eq_zero] at h
    exact h

#print axioms P_mem
#print axioms on_subcomplex
#print axioms chain_map
#print axioms homotopy_zero
#print axioms homotopy_succ
#print axioms normalized
#print axioms H_action
#print axioms P_action
#print axioms relative_cochains
end PairInput
end WallAudit

namespace WallAudit.Tests

/- Acyclic underlying abelian groups need not split equivariantly.
   The order-two action is trivial, swap, negation in degrees 0,1,2. -/
def aug (x : ℤ × ℤ) := x.1 + x.2
def alt (z : ℤ) : ℤ × ℤ := (z,-z)

theorem exact_abelian :
    (∀ z, ∃ x, aug x = z) ∧ (∀ x, aug x = 0 ↔ ∃ z, alt z = x) ∧
    (∀ z, alt z = (0,0) → z = 0) ∧ (∀ x, aug x.swap = aug x) ∧
    (∀ z, (alt z).swap = alt (-z)) := by
  refine ⟨fun z => ⟨(z,0), Int.add_zero z⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩
    constructor
    · intro h
      change a+b = 0 at h
      exact ⟨a, Prod.ext rfl (show -a=b by omega)⟩
    · rintro ⟨z, h⟩
      rw [← h]
      change z + -z = 0
      omega
  · intro z h
    exact congrArg Prod.fst h
  · exact fun x => Int.add_comm x.2 x.1
  · intro z
    simp [alt]

theorem no_equivariant_section :
    ¬ ∃ s : ℤ → ℤ × ℤ, (∀ z, aug (s z) = z) ∧ ∀ z, (s z).swap = s z := by
  rintro ⟨s, hs, he⟩
  have h := hs 1
  have eq : (s 1).2 = (s 1).1 := congrArg Prod.fst (he 1)
  unfold aug at h
  omega

/- Even for a split complex with trivial action the raw fillers need not
   form a homotopy. d₀ is first projection, d₁ is second injection. -/
def d0 (x : ℤ × ℤ) := x.1
def d1 (z : ℤ) : ℤ × ℤ := (0,z)
def D0 (z : ℤ) : ℤ × ℤ := (z,z)
def D1 (x : ℤ × ℤ) := x.2

theorem raw_and_normalized :
    (∀ x, d0 (D0 (d0 x)) = d0 x) ∧ (∀ y, d1 (D1 (d1 y)) = d1 y) ∧
    (let x := ((1,0) : ℤ × ℤ)
     D0 (d0 x) + d1 (D1 x) ≠ x) ∧
    (∀ x, D0 (d0 x) + d1 (D1 (x - D0 (d0 x))) = x) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro _ h
    have : (1 : ℤ) + 0 = 0 := congrArg Prod.snd h
    omega
  · rintro ⟨a,b⟩
    apply Prod.ext
    · exact Int.add_zero a
    · change a + (b - a) = b
      omega

#print axioms exact_abelian
#print axioms no_equivariant_section
#print axioms raw_and_normalized
end WallAudit.Tests

namespace WallAudit
/-- The cellular pair in the paper has relative chains only in degrees
    three and two. The hypotheses are ordinary relative acyclicity there,
    a stable subgroup in degree two and an equivariant differential.
    No equivariant splitting is assumed. -/
theorem cellular {G X Y : Type*} [Group G] [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction G X] [DistribMulAction G Y]
    (A : AddSubgroup X) (d : Y →+ X)
    (stable : ∀ (g : G) x, x ∈ A → g • x ∈ A)
    (equiv : ∀ (g : G) y, d (g • y) = g • d y)
    (acyclic_two : ∀ x, ∃ y, x - d y ∈ A)
    (acyclic_three : ∀ y, d y ∈ A → y = 0) :
    ∃ s : X →+ Y, (∀ (g : G) x, s (g • x) = g • s x) ∧
      (∀ x ∈ A, s x = 0) ∧ (∀ y, s (d y) = y) ∧ (∀ x, x - d (s x) ∈ A) := by
  let h := fun x => Classical.choose (acyclic_two x)
  have hh (x) : x - d (h x) ∈ A := Classical.choose_spec (acyclic_two x)
  have unique (x : X) (y : Y) (hy : x - d y ∈ A) : h x = y := by
    apply sub_eq_zero.mp
    apply acyclic_three
    rw [map_sub]
    simpa only [sub_sub_sub_cancel_left] using A.sub_mem hy (hh x)
  let s : X →+ Y := {
    toFun := h
    map_zero' := unique 0 0 (by rw [map_zero, sub_zero]; exact A.zero_mem)
    map_add' := fun a b => unique _ _ (by
      rw [map_add, add_sub_add_comm]
      exact A.add_mem (hh a) (hh b)) }
  refine ⟨s, fun g x => ?_, fun x hx => ?_, fun y => ?_, hh⟩
  · apply unique
    rw [equiv, ← smul_sub]
    exact stable g _ (hh x)
  · apply unique
    rwa [map_zero, sub_zero]
  · apply unique
    rw [sub_self]
    exact A.zero_mem

#print axioms cellular
end WallAudit
