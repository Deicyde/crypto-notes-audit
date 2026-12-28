import Exact
import Evaluation
import Optimal

/- Specialize the exact quantifier test to polynomial evaluation.
   The nonzero evaluation points let the constant coefficient witness
   every possible small block of zero positions. -/
noncomputable section
namespace Audit206
open Finset RealLDC
open scoped Cardinal Classical

variable {𝔽 : Type} [RCLike 𝔽] {k n q : ℕ} {ρ : ℝ} {a : Fin n → 𝔽}

def DesignTest (𝔽 : Type) (k n q : ℕ) (ρ : ℝ) : Prop :=
  ∀ Z : Finset (Fin n), (Z.card : ℝ) ≤ ρ * n →
    ∀ (d : ℕ) (B : Fin (d+1) → Finset (Fin n)), BlockCover k q Z B →
      Cardinal.mk 𝔽 ≤ ℵ_ (d : Ordinal)

theorem evaluation_test (hk : 0 < k) (inj : Function.Injective a) (nz : ∀ i, a i ≠ 0) :
    PointwiseSuccess q ρ (evalCode k a) ↔ DesignTest 𝔽 k n q ρ := by
  rw [exact_test]
  constructor
  · intro good Z hz d B hb
    choose m one zero using fun i => vanishes_on nz (B i) (hb.1 i) hk
    apply good ⟨0,hk⟩ Z hz d m
    refine ⟨one,fun σ hσ => ?_⟩
    obtain ⟨i,sub⟩ := hb.2 σ hσ.1 hσ.2
    exact ⟨i,fun v hv => zero i v (sub hv)⟩
  · intro good j Z hz d m hm
    let B (i : Fin (d+1)) := univ.filter fun v => evalCode k a (m i) v = 0
    apply good Z hz d B
    refine ⟨fun i => roots_bound inj (m i) j (hm.1 i),fun σ dis cap => ?_⟩
    obtain ⟨i,hi⟩ := hm.2 σ ⟨dis,cap⟩
    exact ⟨i,fun v hv => mem_filter.mpr ⟨mem_univ _,hi v hv⟩⟩

theorem no_uniform (lt : q < k) (nz : ∀ i, a i ≠ 0) (pos : 0 ≤ ρ) :
    ¬IsLocallyDecodable q ρ (evalCode k a) := by
  intro good
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) lt
  obtain ⟨σ,⟨_,cap⟩,works⟩ := good.exists_decodes ⟨0,hk⟩ (Z := ∅)
    (by simpa using mul_nonneg pos (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  obtain ⟨T,_,correct⟩ := works.exists_tree
  obtain ⟨x,one,zero⟩ := vanishes_on nz σ (cap.trans_lt lt) hk
  have hx := correct x 0 (fun v hv => (zero v hv).symm)
  have hzero := correct 0 0 (by simp)
  exact zero_ne_one (hzero.symm.trans (hx.trans one))

theorem half (lt : q < k) (len : n = 2*k) (inj : Function.Injective a) (nz : ∀ i, a i ≠ 0) :
    PointwiseSuccess q (1/2) (evalCode k a) ↔ Cardinal.mk 𝔽 ≤ ℵ_ (q : Ordinal) := by
  rw [evaluation_test (lt_of_le_of_lt (Nat.zero_le _) lt) inj nz]
  have budget : (1/2 : ℝ) * n = (k : ℝ) := by rw [len,Nat.cast_mul,Nat.cast_ofNat];ring
  constructor
  · intro test
    obtain ⟨Z,_,hz⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (n := k) (by rw [card_univ,Fintype.card_fin];omega)
    obtain ⟨B,hb⟩ := omit_one (Z := Z) (by omega) lt
    exact test Z (by rw [budget,hz]) q B hb
  · intro size Z hz d B hb
    rw [budget, Nat.cast_le] at hz
    have le := enough_blocks hb (by omega)
    exact size.trans (Cardinal.aleph_le_aleph.mpr (Nat.cast_le.mpr le))

theorem linear_length {t : ℕ} (size : Cardinal.mk 𝔽 ≤ ℵ_ (t : Ordinal))
    (pos : 0 < q) (lt : q < k) (len : n = 2*(t*(k-1)+1))
    (inj : Function.Injective a) (nz : ∀ i, a i ≠ 0) :
    PointwiseSuccess q (1/2) (evalCode k a) ∧ ¬IsLocallyDecodable q (1/2) (evalCode k a) := by
  refine ⟨(evaluation_test (pos.trans lt) inj nz).mpr ?_,no_uniform lt nz (by norm_num)⟩
  intro Z hz d B hb
  have budget : (1/2 : ℝ) * n = ((t*(k-1)+1 : ℕ) : ℝ) := by
    rw [len,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [budget,Nat.cast_le] at hz
  have le : t ≤ d := by
    by_contra! h
    have upper := size_needed hb pos
    have := Nat.mul_le_mul_right (k-1) (show d+1 ≤ t by omega)
    omega
  exact size.trans (Cardinal.aleph_le_aleph.mpr (Nat.cast_le.mpr le))

theorem explicit {t : ℕ} (size : Cardinal.mk 𝔽 ≤ ℵ_ (t : Ordinal))
    (pos : 0 < q) (lt : q < k) :
    ∃ C : (Fin k → 𝔽) →ₗ[𝔽] (Fin (2*(t*(k-1)+1)) → 𝔽),
      PointwiseSuccess q (1/2) C ∧ ¬IsLocallyDecodable q (1/2) C := by
  let a : Fin (2*(t*(k-1)+1)) → 𝔽 := fun i => ((i.val + 1 : ℕ) : 𝔽)
  have inj : Function.Injective a := fun i j eq =>
    Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R := 𝔽) eq))
  have nz (i) : a i ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact ⟨evalCode k a,linear_length size pos lt rfl inj nz⟩

/-- Q is the order of an auxiliary finite field used only for the sets
    of positions. The alphabet of the evaluation code is still 𝔽. -/
theorem affine_threshold (F : Type) [Field F] [Fintype F] {b : ℕ}
    (pos : 0 < q) (lt : q < k)
    (dim : k = Fintype.card F ^ (q-1) * b + 1)
    (len : n = 2 * (Fintype.card F ^ q * b))
    (inj : Function.Injective a) (nz : ∀ i, a i ≠ 0) :
    PointwiseSuccess q (1/2) (evalCode k a) ↔
      Cardinal.mk 𝔽 ≤ ℵ_ ((Fintype.card F * (∑ i ∈ range q, Fintype.card F ^ i) - 1 : ℕ) : Ordinal) := by
  let s := Fintype.card F ^ q * b
  have split : n = 2 * s := len
  have fits : s ≤ (univ : Finset (Fin n)).card := by rw [card_univ,Fintype.card_fin];omega
  have budget : (1/2 : ℝ) * n = (s : ℝ) := by rw [split,Nat.cast_mul,Nat.cast_ofNat]; ring
  rw [evaluation_test (pos.trans lt) inj nz]
  constructor
  · intro test
    obtain ⟨Z,_,hz⟩ := exists_subset_card_eq fits
    have rem : n - Z.card = s := by omega
    obtain ⟨d,B,hb,eq⟩ := Affine.optimal F Z pos lt (b := b) rem dim
    rw [← eq, Nat.add_sub_cancel]
    exact test Z (by rw [budget,hz]) d B hb
  · intro size Z hz d B hb
    rw [budget, Nat.cast_le] at hz
    obtain ⟨Z',sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ Z) hz fits
    have cover : BlockCover k q Z' B := ⟨hb.1,fun σ clean => hb.2 σ (clean.mono_right sub)⟩
    have rem : n - Z'.card = Fintype.card F * (k-1) := by
      rw [dim,Nat.add_sub_cancel,← mul_assoc,← pow_succ',Nat.sub_add_cancel pos]
      change n - Z'.card = s
      omega
    have bound := incidence_bound cover rem Fintype.one_lt_card pos lt
    exact size.trans (Cardinal.aleph_le_aleph.mpr (Nat.cast_le.mpr (by omega)))

open Filter in
/-- For any fixed positive query count, even an eventual quadratic lower
    bound at half corruption would force the large-index alternative. -/
theorem growth_iff (source : SuperpolynomialLength) (F : Type) [RCLike F] (pos : 0 < q) :
    (∀ t : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ (n : ℕ) (C : (Fin k → F) →ₗ[F] Fin n → F), PointwiseSuccess q (1/2) C → k^t < n) ↔
      ∀ t : ℕ, ℵ_ (t : Ordinal) < Cardinal.mk F := by
  constructor
  · intro growth t
    by_contra! size
    obtain ⟨k,hk,lt,big⟩ := ((growth 2).and
      ((eventually_gt_atTop q).and (eventually_ge_atTop (2*t+2)))).exists
    obtain ⟨C,yes,_⟩ := explicit size pos lt
    have bound := hk _ C yes
    have one : 1 ≤ k := by omega
    have a := Nat.mul_le_mul_right k big
    have b := Nat.mul_le_mul_left t (Nat.sub_le k 1)
    nlinarith
  · intro large t
    filter_upwards [source q t (1/2) (by norm_num)] with k lower n C h
    exact lower F n C ((unbounded_index large).mp h)

#print axioms growth_iff
#print axioms affine_threshold
#print axioms evaluation_test
#print axioms no_uniform
#print axioms half
#print axioms linear_length
#print axioms explicit
end Audit206
