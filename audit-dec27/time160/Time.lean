import Effective
import SizeDepth.RAM.Textbook
import SizeDepth.RAM.Speedup
import Shared.LinearAlgebra.Logb

/-! A computable monotone stabilization clock. The running-time guard of
Theorem 10.3(a) is distinct from the width and packing guards. -/

namespace SizeDepth.ClockTest
open Complexity Shared Real Filter
open Effective (trailing position position_large trailing_position evaluate evaluate_correct)

def stage : ℕ → ℕ
  | 0 => 4
  | j+1 => 2 ^ (2*((stage j + 2)^8)+2)

def lag (j : ℕ) := 2 ^ (2*((stage j + 2)^8)+1)

theorem lag_le (j : ℕ) : lag j ≤ stage (j+1) := by
  rw [stage, lag]
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

theorem large_lag (j : ℕ) : stage j < lag j := by
  have le : stage j + 2 ≤ (stage j + 2)^8 := Nat.le_self_pow (by decide) _
  unfold lag
  exact lt_of_le_of_lt (show stage j ≤ 2*((stage j + 2)^8)+1 by omega) Nat.lt_two_pow_self

theorem increasing : StrictMono stage := by
  apply strictMono_nat_of_lt_succ
  intro j
  exact (large_lag j).trans_le (lag_le j)

theorem lower (j : ℕ) : 2 ≤ stage j ∧ j ≤ stage j :=
  ⟨le_trans (by decide : 2 ≤ stage 0) (increasing.monotone (Nat.zero_le j)),increasing.id_le j⟩

def test (j : ℕ) : Bool :=
  let Z := Effective.Decoder.machine.read (trailing j j)
  evaluate Z (List.replicate (stage j) false) ((stage j)^3) Z.initial

def delayed (n j : ℕ) : ℕ := if stage j ≤ n ∧ test j = true then lag j else 0

def budget (n : ℕ) := max (max 2 n) ((Finset.range (n+1)).sup (delayed n))

def target : Lang := {x | ∀ j, stage j = x.length → test j ≠ true}

theorem two (n : ℕ) : 2 ≤ budget n := le_trans (le_max_left ..) (le_max_left ..)

theorem grows : Monotone budget := by
  intro n m h
  apply max_le_max (max_le_max le_rfl h)
  refine Finset.sup_le fun j hj => le_trans ?_ (Finset.le_sup
    (s := Finset.range (m+1)) (f := delayed m)
    (show j ∈ Finset.range (m+1) by simp at hj ⊢; omega))
  unfold delayed
  by_cases hit : stage j ≤ n ∧ test j = true
  · rw [ite_eq_left hit, ite_eq_left (show stage j ≤ m ∧ test j = true from ⟨hit.1.trans h,hit.2⟩)]
  · rw [ite_eq_right hit]
    exact Nat.zero_le _

theorem late {j : ℕ} (h : test j = true) : lag j ≤ budget (stage j) := by
  have mem : j ∈ Finset.range (stage j+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (lower j).2)
  exact le_trans (by simpa [delayed,h] using
    (Finset.le_sup (f := delayed (stage j)) mem)) (le_max_right ..)

theorem early {j : ℕ} (h : test j ≠ true) : budget (stage j) = stage j := by
  refine le_antisymm (max_le (max_le (lower j).1 le_rfl) ?_) ((le_max_right ..).trans (le_max_left ..))
  refine Finset.sup_le fun i _ => ?_
  unfold delayed
  split
  · next h' =>
      have hle := increasing.le_iff_le.mp h'.1
      have hne : i ≠ j := by rintro rfl; exact h h'.2
      exact (lag_le i).trans (increasing.monotone (by omega))
  · exact Nat.zero_le _

theorem target_iff (j : ℕ) {x : List Bool} (hx : x.length = stage j) :
    x ∈ target ↔ test j ≠ true := by
  refine ⟨fun h => h j hx.symm,fun h i hi => ?_⟩
  rwa [increasing.injective (hi.trans hx)]

theorem test_sound {Z : AlternatingMachine} {x : List Bool} {k : ℕ} {c : Z.Config}
    (he : evaluate Z x k c = true) : Z.Accepts x c := by
  induction k generalizing c with
  | zero =>
    rw [evaluate] at he
    cases hk : Z.kind c.state <;> simp [hk] at he
    exact .accepting hk
  | succ k ih =>
    rw [evaluate] at he
    cases hk : Z.kind c.state <;> simp [hk] at he
    · rcases he with he|he
      · exact .existential false hk (ih he)
      · exact .existential true hk (ih he)
    · exact .universal hk (by rintro (_|_) <;> [exact ih he.1; exact ih he.2])
    · exact .accepting hk

/-- The time cap is needed only for members. The input is the string of
zeros, and its length may be arbitrarily large. -/
theorem diagonal (Z : AlternatingMachine) (N : ℕ) :
    ∃ j, N ≤ stage j ∧
      let x := List.replicate (stage j) false
      ¬ ((Z.Accepts x Z.initial ↔ x ∈ target) ∧
        (x ∈ target → Z.HaltsWithin x Z.initial ((stage j)^3))) := by
  obtain ⟨i,hi⟩ := Effective.Decoder.machine.onto Z
  let j := position i N
  have hj := position_large i N
  refine ⟨j, hj.2.trans (lower j).2, ?_⟩
  let x := List.replicate (stage j) false
  have hx : x.length = stage j := List.length_replicate
  have ht : test j = evaluate Z x ((stage j)^3) Z.initial := by
    unfold test
    rw [trailing_position i N j hj.1.le, hi]
  change ¬ ((Z.Accepts x Z.initial ↔ x ∈ target) ∧
    (x ∈ target → Z.HaltsWithin x Z.initial ((stage j)^3)))
  rintro ⟨ok,time⟩
  have member : x ∈ target := (target_iff j hx).mpr fun h =>
    (target_iff j hx).mp (ok.mp (test_sound (ht.symm.trans h))) h
  apply (target_iff j hx).mp member
  rw [ht]
  exact (evaluate_correct (time member) le_rfl).mpr (ok.mpr member)

def width (n : ℕ) := 32 * n.log2 + 32

noncomputable def cost (a n : ℕ) := n +
    ⌈(budget n : ℝ) ^ (3 / 4 : ℝ) * (width n + logb 2 (budget n)) ^ a⌉₊

theorem early_cost (a : ℕ) : ∀ᶠ n : ℕ in atTop, budget n = n → cost a n ≤ n+n^2 := by
  have ev := ((exponentAtMost_logarithm 33).pow_small a) 1 one_pos
  filter_upwards [ev,eventually_ge_atTop 2] with n hn two' h
  have hi : (↑(33*n.log2 + 33 : ℕ) : ℝ)^a ≤ n := by simpa using hn
  have r : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have pos : 0 ≤ logb 2 (n:ℝ) := logb_nonneg (by norm_num) r
  unfold cost
  rw [h]
  refine Nat.add_le_add_left (Nat.ceil_le.mpr ?_) _
  push_cast
  rw [sq]
  refine mul_le_mul ?_ (le_trans (pow_le_pow_left₀ (by positivity) ?_ a) hi) (by positivity) (by positivity)
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le r
      (by norm_num : (3/4:ℝ) ≤ 1)
  · unfold width
    push_cast
    linarith [logb_lt_log2_add_one n]

theorem outside (a : ℕ) : target ∉ ATIME (cost a) := by
  rintro ⟨Z,c,hZ⟩
  obtain ⟨N,fast⟩ := eventually_atTop.mp (early_cost a)
  obtain ⟨j,large,wrong⟩ := diagonal Z (max N (3*c))
  let n := stage j
  let x := List.replicate n false
  have hx : x.length = n := List.length_replicate
  obtain ⟨bound,ok⟩ := hZ x
  apply wrong
  refine ⟨ok,fun mem => ?_⟩
  have he : budget n = n := early ((target_iff j hx).mp mem)
  rw [hx] at bound
  refine bound.of_le ?_
  have pos : 2 ≤ n := (lower j).1
  have b : 3*c ≤ n := (le_max_right ..).trans large
  have u : cost a n ≤ n+n^2 := fast n ((le_max_left ..).trans large) he
  calc
    _ ≤ c * (3*n^2) := by
      have le : cost a n + 1 ≤ 3*n^2 := by nlinarith
      simpa [mul_add] using Nat.mul_le_mul_left c le
    _ ≤ n^3 := by nlinarith [Nat.mul_le_mul_right (n^2) b]

theorem legal : RAM.InputFits width (fun _ => 1) := by
  intro n
  have hw : n.log2+1 ≤ width n := by unfold width; omega
  have room := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)
  simp only [one_mul]
  omega

theorem layout (S : ℕ → ℕ) (long : ∀ n, n ≤ S n) :
    ∀ g ∈ [width, fun _ => 1], ConstructibleIn g S := by
  simp only [List.forall_mem_cons]
  exact ⟨constructibleIn_of_btime (by unfold width; polytime) long, InTime.const _, nofun⟩

/-- A machine invariant, with one constant slack factor for all lengths.
The processor implementation is a separate written argument. -/
def Signal (R : RAM) : Prop :=
  ∃ c : ℕ, ∀ x : List Bool, ∀ t : ℕ,
    let bit := (R.run (width x.length) 1 x t).1.val.val % 2
    (bit ≠ 1 → ∃ j, stage j = x.length ∧ test j = true) ∧
    (∀ j, stage j = x.length → test j = true → c * lag j + c ≤ t → bit ≠ 1)

theorem decides {R : RAM} (hs : Signal R) : R.Decides width (fun _ => 1) target budget := by
  obtain ⟨c,hc⟩ := hs
  refine ⟨c,fun x t ht => ?_⟩
  obtain ⟨sound,complete⟩ := hc x t
  constructor
  · intro b j hj tr
    have le := late tr
    rw [hj] at le
    exact complete j hj tr (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left c le) c) ht) b
  · intro mem
    by_contra bad
    obtain ⟨j,hj,tr⟩ := sound bad
    exact mem j hj tr

theorem clock_required {R : RAM} (hu : R.IsUniform) (hs : Signal R) :
    ¬ ConstructibleIn budget (fun n => n + ⌈(budget n : ℝ) ^ (3 / 4 : ℝ)⌉₊) := by
  intro ok
  obtain ⟨a,sim⟩ := ram_speedup R hu
  apply outside a
  refine sim width (fun _ => 1) budget target legal two ?_ (decides hs)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · exact layout _ (fun _ => Nat.le_add_right ..) _ List.mem_cons_self
  · exact layout _ (fun _ => Nat.le_add_right ..) _ (by simp)
  · exact ok

#print axioms increasing
#print axioms grows
#print axioms late
#print axioms early
#print axioms target_iff
#print axioms test_sound
#print axioms diagonal
#print axioms early_cost
#print axioms outside
#print axioms legal
#print axioms layout
#print axioms decides
#print axioms clock_required
end SizeDepth.ClockTest
