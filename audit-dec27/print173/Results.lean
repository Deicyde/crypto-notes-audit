import Core

/- The separation proofs use the pinned upper and lower estimates and
simulations. Keep both sizes visible and specify the witness at every
parameter, including the root chosen for the depth theorem. -/
namespace Print173
open ProofSystems Complexity DepthHierarchy DepthHierarchy.LK Trim173

abbrev Family := ℕ → ℕ → ℕ → CNF ℕ

structure Specification (P : Family) : Prop where
  named : ∀ d k n, 2 ≤ n → 1 ≤ k → k ≤ n → ∃ b, (paper d k n).Renamed b (P d k n)
  small : ∀ d k n, 2 ≤ n → 1 ≤ k → k ≤ n → (P d k n).size ≤ n ^ (386 * (d+1))

structure Sizes (P : Family) (c d k n : ℕ) : Prop where
  three : (P d k n).WidthAtMost 3
  large : n^(d+1) ≤ paperSize (paper d k n)
  fits : 3 * paperSize (paper d k n) ≤ 2 * (P d k n).size
  small : (P d k n).size ≤ n^(c * (d+1))

structure Fan (P : Family) (c d k n : ℕ) : Prop extends Sizes P c d k n where
  easy : ∃ L, LK.Refutation (DepthFanIn d (k+1)) (P d k n) L ∧
    LK.size L ≤ (paperSize (paper d k n))^c
  hard : ∀ L, LK.Refutation (DepthFanIn d k) (P d k n) L → 2^n ≤ LK.size L

def DepthWitness (P : Family) : Prop :=
  ∃ (c : ℕ) (δ : ℝ), 0 < δ ∧ ∀ d N : ℕ, 1 ≤ d → 2 ^ (c * d) ≤ N →
    ∃ n : ℕ, 2 ≤ n ∧ (P (d-1) n n).WidthAtMost 3 ∧
      paperSize (paper (d-1) n n) ≤ (P (d-1) n n).size ∧ (P (d-1) n n).size ≤ N ∧
      (∃ L, LK.Refutation (Depth d) (P (d-1) n n) L ∧ LK.size L ≤ N ^ c) ∧
      (∀ L, LK.Refutation (Depth (d-1)) (P (d-1) n n) L →
        (2 : ℝ) ^ (N : ℝ) ^ (δ / d) ≤ LK.size L)

def ResWitness (P : Family) : Prop :=
  ∃ c : ℕ, ∀ k n : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n →
    (P 0 k n).WidthAtMost 3 ∧ (P 0 k n).size ≤ n ^ c ∧
      (∃ L, Res.Refutation (k + 1) (P 0 k n) L ∧ Res.size L ≤ n ^ c) ∧
      (∀ L, Res.Refutation k (P 0 k n) L → 2 ^ n ≤ L.length)

def FregeWitness (P : Family) : Prop :=
  ∀ F : Frege.System, F.Complete fregeBasis → ∃ c : ℕ, ∀ d n : ℕ, 1 ≤ d → c ≤ n →
    Sizes P c (d-1) 1 n ∧
    (∃ L, FregeRefutation F (d + c) (P (d-1) 1 n) L ∧
      Frege.proofSize L ≤ (paperSize (paper (d-1) 1 n)) ^ c) ∧
    (∀ L, FregeRefutation F d (P (d-1) 1 n) L → 2 ^ n ≤ Frege.proofSize L)

variable {P : Family} {c d k n : ℕ}

theorem Sizes.le (h : Sizes P c d k n) : paperSize (paper d k n) ≤ (P d k n).size := by
  have := h.fits
  omega

theorem Specification.sizes (H : Specification P) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hc : 386 ≤ c) (d : ℕ) : Sizes P c d k n := by
  obtain ⟨_,hg⟩ := H.named d k n hn hk hkn
  refine ⟨fun C hc => ?_, Transfer.printed_lower d k n hn hk,
    Bounds.own_size (Gap.paper_unique d k n hk) (Bounds.printed d k n hk) hg,
    (H.small d k n hn hk hkn).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ hc))⟩
  obtain ⟨i,rfl⟩ := (hg.mem_iff C).mp hc
  exact le_rfl

theorem Specification.fan (H : Specification P) :
    ∃ c, 0 < c ∧ ∀ d k n, 2 ≤ n → 1 ≤ k → k ≤ n → Fan P c d k n := by
  obtain ⟨_,_,_,_,separates⟩ := exists_separates
  obtain ⟨e,upper⟩ := upper_bound
  refine ⟨386+e, by omega, fun d k n hn hk hkn => ?_⟩
  have h := separates d k n hn hk hkn
  obtain ⟨a,hf⟩ := h.named
  obtain ⟨_,hg⟩ := H.named d k n hn hk hkn
  obtain ⟨⟨L,R,short⟩,hard⟩ := Transfer.fan_in hn hk hf hg
    (upper d k n hn hk hkn a _ hf) (fun _ => h.lower_bound hn)
  have sizes := H.sizes hn hk hkn (Nat.le_add_right 386 e) d
  have big := (Nat.le_self_pow d.succ_ne_zero n).trans sizes.large
  refine ⟨sizes, ⟨L,R,short.trans ?_⟩,hard⟩
  exact (Nat.pow_le_pow_left (min_le_right _ _) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem Specification.depth (H : Specification P) : DepthWitness P := by
  obtain ⟨c,hc,fan⟩ := H.fan
  refine ⟨c, 1 / (2 * c), by positivity, fun d N hd hN => ?_⟩
  obtain ⟨n,hn,le,root⟩ := exists_root (Nat.mul_pos hc hd) hN
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h := fan d n n hn (by omega) le_rfl
  have small := h.small.trans le
  obtain ⟨L,R,short⟩ := h.easy
  refine ⟨n, hn, h.three, h.le, small, ⟨L, R.mono fun _ => DepthFanIn.depth,
    short.trans (Nat.pow_le_pow_left (h.le.trans small) c)⟩, fun lines r => ?_⟩
  have long := h.hard _ (r.mono fun _ => Depth.depthFanIn)
  rw [div_div, mul_assoc, ← Nat.cast_mul]
  calc _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) root
       _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast long

theorem Specification.res (H : Specification P) : ResWitness P := by
  obtain ⟨c,τ,_,_,separates⟩ := exists_separates
  obtain ⟨t,simulates⟩ := res_simulates
  refine ⟨386 + c*c*t, fun k n hn hk hkn => ?_⟩
  have h := separates 0 k n hn hk hkn
  obtain ⟨_,hf⟩ := h.named
  obtain ⟨_,hg⟩ := H.named 0 k n hn hk hkn
  have small : (τ 0 k n).size ≤ n^c := by simpa using h.small
  obtain ⟨L,R,short⟩ := h.easy
  obtain ⟨L',R',short'⟩ := simulates (k+1) _ L k.succ_pos R
  refine Trim173.Resolution.res_separation (separating_both 0 k n) hf hg k n _
    (by simpa using (H.sizes hn hk hkn (Nat.le_add_right 386 (c*c*t)) 0).small)
    ⟨L',R',?_⟩ (fun _ r => le_trans (by omega) (h.hard.res_lines (by omega) h.three r))
  calc Res.size L' ≤ ((n ^ c) ^ c) ^ t :=
        short'.trans (Nat.pow_le_pow_left (short.trans_le (Nat.pow_le_pow_left small c)) t)
       _ ≤ _ := by rw [← pow_mul n, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem Specification.frege (H : Specification P) : FregeWitness P := by
  intro F hF
  obtain ⟨_,_,_,_,separates⟩ := exists_separates
  obtain ⟨e,upper⟩ := upper_bound
  obtain ⟨t,simulates⟩ := frege_simulates hF
  obtain ⟨s,schemes⟩ : ∃ s, ∀ rule ∈ F, (Defender.schemes rule).length ≤ s :=
    ⟨_, fun _ h => List.le_sum_of_mem (List.mem_map_of_mem (f := fun rule => (Defender.schemes rule).length) h)⟩
  let C := 386 + (e+1)*t + t + s + 2
  refine ⟨C, fun d n hd hn => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hd
  have two : 2 ≤ n := by unfold C at hn; omega
  have h := separates d 1 n two le_rfl (by omega)
  obtain ⟨a,hf⟩ := h.named
  obtain ⟨_,hg⟩ := H.named d 1 n two le_rfl (by omega)
  obtain ⟨L,R,short⟩ := upper d 1 n two le_rfl (by omega) a _ hf
  obtain ⟨L',R',short'⟩ := simulates (d+1) _ L (R.mono fun _ => DepthFanIn.depth)
  have sizes := H.sizes two (k := 1) le_rfl (by omega) (c := C) (by unfold C; omega) d
  have big := (Nat.le_self_pow d.succ_ne_zero n).trans sizes.large
  have sourceHard : ∀ M, FregeRefutation F (d+1) _ M → 2^n ≤ Frege.proofSize M :=
    fun _ r => le_trans (by omega) (h.hard.frege_size (by omega)
      (fun rule mem => (schemes rule mem).trans_lt (by unfold C at hn; omega)) h.three r)
  obtain ⟨⟨M,r,b⟩,hard⟩ := Transfer.frege (d:=d+1) (e:=e) (t:=t) (by omega) two hf hg F
    ⟨L',R',short'.trans (Nat.pow_le_pow_left (Nat.succ_le_succ short) t)⟩ sourceHard
  refine ⟨sizes, ⟨M,⟨r.refutation, r.basis, fun A ha => (r.depth A ha).trans (by unfold C; omega)⟩,
    b.trans ?_⟩,hard⟩
  apply (Nat.pow_le_pow_left (min_le_right _ _) _).trans
  change paperSize (paper d 1 n) ^ ((e+1)*t) ≤ paperSize (paper d 1 n) ^ C
  exact Nat.pow_le_pow_right ((show 0 < n by omega).trans_le big) (by unfold C; omega)

#print axioms Sizes.le
#print axioms Specification.sizes
#print axioms Specification.fan
#print axioms Specification.depth
#print axioms Specification.res
#print axioms Specification.frege
end Print173
