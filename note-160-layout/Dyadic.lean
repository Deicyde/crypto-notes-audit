import Processor
import WidthProgram

/-!
# Just one bit, only at powers of two

The two nondecreasing width schedules agree at every length except
possibly powers of two. Even there they differ by at most one.
The same hard language is recovered by reading the packing, or by
observing wraparound in a fixed five-instruction word RAM.
-/
namespace SizeDepth.Effective.Dyadic
open Complexity Filter Shared

def flag (n : ℕ) : Bool :=
  if n = 2^n.log2 ∧ 0 < n.log2 then
    oppose (Decoder.machine.read (trailing n.log2 n.log2)) n
  else false

def narrow (n : ℕ) : ℕ := if flag n then 2 * n.log2 + 1 else width n

def target : Lang := {x | flag x.length = true}

theorem bounds (n : ℕ) :
    2 ≤ narrow n ∧ n.log2+1 ≤ narrow n ∧ narrow n ≤ width n ∧ width n ≤ narrow n + 1 := by
  unfold narrow width
  split
  · rename_i yes
    have pos : 0 < n.log2 := by
      unfold flag at yes
      split at yes
      · exact (show n = 2^n.log2 ∧ 0 < n.log2 from ‹_›).2
      · contradiction
    omega
  · omega

theorem rare (n : ℕ) (h : narrow n ≠ width n) : 0 < n.log2 ∧ n = 2^n.log2 := by
  unfold narrow flag at h
  split at h
  · exact And.symm ‹_›
  · simp at h

theorem log_mono {m n : ℕ} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases hm : m = 0
  · simp [hm]
  exact (Nat.le_log2 (by omega : n ≠ 0)).mpr ((Nat.log2_self_le hm).trans h)

theorem schedules : Monotone width ∧ Monotone narrow := by
  constructor
  · intro m n h
    have := log_mono h
    unfold width
    omega
  · intro m n h
    obtain ⟨_,_,am,bm⟩ := bounds m
    obtain ⟨_,_,an,bn⟩ := bounds n
    have log := log_mono h
    by_cases hn : narrow n = width n
    · unfold width at *
      omega
    obtain ⟨pos,eq⟩ := rare n hn
    by_cases lt : m.log2 < n.log2
    · unfold width at *
      omega
    have same : m.log2 = n.log2 := by omega
    have hm : m ≠ 0 := by intro z; simp [z] at same; omega
    have le := Nat.log2_self_le hm
    rw [same, ← eq] at le
    rw [Nat.le_antisymm h le]

theorem odd (n : ℕ) : narrow n % 2 = 1 ↔ flag n = true := by
  unfold narrow width
  cases flag n <;> simp <;> omega

theorem assigned (Z : AlternatingMachine) :
    ∃ i, ∀ j, let n := 2^position i j
      flag n = oppose Z n := by
  obtain ⟨i,eq⟩ := Decoder.machine.onto Z
  refine ⟨i,fun j => ?_⟩
  have pos : 0 < position i j := Nat.zero_le i |>.trans_lt (position_large i j).1
  simp only [flag,Nat.log2_two_pow, pos, and_self, if_true,
    trailing_position i j (position i j) (position_large i j).1.le,eq]

theorem errors (Z : AlternatingMachine) (T : Nat → Nat) (c : Nat)
    (h : ∀ᶠ n in atTop, T n ≤ (n+1)^n)
    (halts : ∀ x : List Bool, Z.HaltsWithin x Z.initial (c * T x.length + c)) :
    ∃ i J : Nat, ∀ j ≥ J, let n := 2^position i j
      ∃ bad : List (List Bool), bad.Nodup ∧ 2^n ≤ 2 * bad.length ∧
        ∀ x ∈ bad, x.length = n ∧ ¬ (Z.Accepts x Z.initial ↔ x ∈ target) := by
  obtain ⟨N,ht⟩ := eventually_atTop.mp h
  obtain ⟨i,eq⟩ := assigned Z
  refine ⟨i,max N (2*c),fun j large => ?_⟩
  let n := 2^position i j
  have big : j ≤ n := (position_large i j).2.trans Nat.lt_two_pow_self.le
  have enough := room c (T n) n (by omega) (ht _ (by omega))
  obtain ⟨bad,nd,many,wrong⟩ := half_for_any_forecast Z n
  refine ⟨bad,nd,many,fun x hx => ?_⟩
  obtain ⟨len,ne⟩ := wrong x hx
  refine ⟨len,fun correct => ne ?_⟩
  change Z.Accepts x Z.initial ↔ flag x.length = true at correct
  rw [len, show flag n = oppose Z n from eq j] at correct
  have halt := halts x
  rw [len] at halt
  exact Bool.eq_iff_iff.mpr ((evaluate_correct halt enough).trans correct)

theorem outside {T : Nat → Nat} (h : ∃ d : Nat, ∀ᶠ n in atTop, T n ≤ (n+1)^d) :
    target ∉ ATIME T := by
  obtain ⟨d,bound⟩ := h
  rintro ⟨Z,c,good⟩
  obtain ⟨i,J,err⟩ := errors Z T c ((bound.and (eventually_ge_atTop d)).mono
    fun n hn => hn.1.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hn.2)) (fun x => (good x).1)
  obtain ⟨bad,_,many,all⟩ := err J le_rfl
  have nonempty : bad ≠ [] := by
    have := Nat.two_pow_pos (2^position i J)
    intro empty
    rw [empty,List.length_nil] at many
    omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil bad nonempty
  exact (all x hx).2 (good x).2

theorem short : ExponentAtMost narrow 0 :=
  (exponentAtMost_logarithm 2).of_le (fun n => (bounds n).2.2.1)

theorem legal : RAM.InputFits width narrow := by
  intro n
  obtain ⟨two,big,le,_⟩ := bounds n
  have h := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos (big.trans le))
  exact ⟨by omega,le,le_trans (by omega : n ≤ 2^width n-1)
    (Nat.le_mul_of_pos_left _ (by omega : 0 < narrow n))⟩

theorem instant (T : Nat → Nat) : constantState.Decides width narrow target T := by
  refine ⟨1,fun x t _ => ?_⟩
  have big : narrow x.length < 2^width x.length := (legal x.length).2.1.trans_lt Nat.lt_two_pow_self
  rw [state, val_wordOf_of_lt big]
  exact odd x.length

theorem outside_speedup (a : Nat) : target ∉ ATIME
    (fun n => n + ⌈(2 : ℝ) ^ (3 / 4 : ℝ) *
      ((↑(2*n.log2+2) : ℝ) + Real.logb 2 (2 : ℝ)) ^ a⌉₊) := by
  refine outside ⟨2*a+2,(eventually_ge_atTop (2 : Nat)).mono ?_⟩
  intro n hn
  have small : (2:ℝ)^(3/4:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3/4:ℝ) ≤ 1)
  have raw : ⌈(2 : ℝ) ^ (3 / 4 : ℝ) *
      ((↑(2*n.log2+2) : ℝ) + Real.logb 2 (2 : ℝ)) ^ a⌉₊ ≤ 2*(2*n.log2+3)^a := by
    apply Nat.ceil_le.mpr
    rw [Real.logb_self_eq_one (by norm_num)]
    push_cast
    have add : (2:ℝ) * n.log2 + 2 + 1 = 2 * n.log2 + 3 := by ring
    rw [add]
    exact mul_le_mul_of_nonneg_right small (by positivity)
  have base : 2*n.log2+3 ≤ (n+1)^2 := by
    nlinarith [Nat.log2_le_self n]
  have upper := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left base a)
  rw [← Nat.pow_mul] at upper
  have le : n+2 ≤ (n+1)^2 := by nlinarith
  have p : 0 < (n+1)^(2*a) := Nat.pow_pos (Nat.succ_pos n)
  have enough := Nat.mul_le_mul_right ((n+1)^(2*a)) le
  rw [Nat.add_mul] at enough
  have cover := Nat.le_mul_of_pos_right n p
  rw [Nat.pow_add, Nat.mul_comm ((n+1)^(2*a))]
  omega

theorem no_fast_layout :
    ¬ ConstructibleIn narrow (fun n => n + ⌈(2 : ℝ) ^ (3 / 4 : ℝ)⌉₊) := by
  intro fast
  obtain ⟨a,simulate⟩ := ram_speedup constantState uniform
  apply outside_speedup a
  refine simulate width narrow (fun _ => 2) target legal (fun _ => le_rfl) ?_ (instant _)
  intro g hg
  rcases List.mem_cons.mp hg with rfl|h
  · exact clocks _ (fun _ => Nat.le_add_right ..) _ List.mem_cons_self
  rcases List.mem_cons.mp h with rfl|h
  · exact fast
  exact clocks _ (fun _ => Nat.le_add_right ..) _ (List.mem_cons_of_mem _ h)

open Classical in
theorem five (x : List Bool) :
    WidthProgram.program.Outputs (narrow x.length) (x.map Bool.toNat) []
      [if x ∈ target then 1 else 0] 5 := by
  have h : (if x ∈ target then 1 else 0) = narrow x.length % 2 := by
    have eq : narrow x.length % 2 = 1 ↔ x ∈ target := odd _
    split
    · rename_i mem
      exact (eq.mpr mem).symm
    · rename_i nonmem
      have ne := mt eq.mp nonmem
      omega
  rw [h]
  exact WidthProgram.outputs _ (bounds _).1 _

#print axioms flag
#print axioms schedules
#print axioms bounds
#print axioms rare
#print axioms errors
#print axioms outside
#print axioms short
#print axioms legal
#print axioms instant
#print axioms outside_speedup
#print axioms no_fast_layout
#print axioms five

end SizeDepth.Effective.Dyadic
