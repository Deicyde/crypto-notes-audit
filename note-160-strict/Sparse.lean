import First
import Partial

/-!
# Strict formulas on a sparse set of bit lengths

It is enough to cover 2^j + 11 bits, for j an arbitrary natural number.
The eleven extra bits come from FreshPad.exact_padding. Rounding the
padding budget to a power of two changes it by at most a factor of two.
-/

namespace SizeDepth.Strict
open Complexity Shared GuessedPacking GuessedPacking.Domain

def Sparse (x : TapeWord) : Prop := Promise x ∧ ∃ j : ℕ, x.length = 2^j + 11

def rounded (b : ℕ) : ℕ := 2 ^ ((budget b).log2 + 1)

theorem rounded_bounds (b : ℕ) : budget b < rounded b ∧ rounded b ≤ 2 * budget b := by
  have pos : 0 < budget b := by unfold budget; positivity
  refine ⟨Nat.lt_log2_self,?_⟩
  unfold rounded
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le pos.ne')

theorem rounded_level (b : ℕ) : level (4 * rounded b + 11) ≤ b.log2 := by
  let d := b.log2 + 1
  have hb : b+1 ≤ 2^d := Nat.lt_log2_self
  have hd : d ≤ 2^d := Nat.lt_two_pow_self.le
  have h : budget b ≤ 16 * 2^(2*d) := by
    rw [two_mul, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hb
  have h2 : 4 * rounded b + 11 < 2^(2*d + 8) := by
    rw [pow_add]
    have h1 : 0 < 2^(2*d) := by positivity
    have := (rounded_bounds b).2
    omega
  have h3 := (Nat.log2_lt (by omega : 4 * rounded b + 11 ≠ 0)).2 h2
  unfold level
  unfold d at h3
  omega

theorem fixed_sparse (M : ℕ) : FixedReductions (fun x => Sparse x ∧ M ≤ x.length) := by
  intro a b ha ab Y hY
  obtain ⟨p, ap, pb⟩ := exists_between ab
  obtain ⟨d, ad, dp⟩ := exists_between ap
  obtain ⟨Φ, reduces, prints⟩ := ready_reduction hY ha.le ad
  have hd := ha.trans ad
  obtain ⟨B, easy, bound, _, size⟩ := padding_schedule prints hd.le dp
  have fast : InTime (fun x => x) (fun x => encode (Φ x)) fun x => power p x.length :=
    prints.mono (.of_le fun x => power_le_power (zero_lt_one.trans hd) dp.le x.length)
  let D (n : ℕ) := B n + M
  let A (n : ℕ) := rounded (D n)
  have easyD : BTime enc fun n : Binary ℕ => D n.val := easy.addNat (.const M)
  have easyB : BTime enc fun n : Binary ℕ => budget (D n.val) :=
    ((BTime.const 16).mulNat (easyD.log2.btime.addNat (.const 1))).mulNat (easyD.addNat (.const 1))
  have easyA : BTime enc fun n : Binary ℕ => A n.val :=
    (BTime.const 2).powNat (easyB.log2.addNat (.const 1))
  have hp := (zero_lt_one.trans (ha.trans ap)).le
  have sizeD : ExponentAtMost D p := size.add_const hp M
  have sizeB : ExponentAtMost (fun n => budget (D n)) p := by
    have small : ExponentAtMost (fun n => 16 * ((D n).log2 + 1)) 0 := by
      simpa only [Nat.log2_eq_log_two] using (sizeD.log.add_const le_rfl 1).const_mul 16
    apply ((sizeD.add_const hp 1).mul_small small).of_le
    intro n
    dsimp only [budget]
    rw [mul_comm]
  have sizeA : ExponentAtMost A p := (sizeB.const_mul 2).of_le fun n => (rounded_bounds (D n)).2
  have floor (n) : D n + 1 ≤ A n :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 16 * ((D n).log2 + 1))).trans (rounded_bounds (D n)).1.le
  have room (x : TapeWord) : (encode (Φ x)).length ≤ D x.length :=
    (bound x).trans (Nat.le_add_right ..)
  let Ψ (x : TapeWord) := FreshPad.pad (Φ x) (A x.length)
  have info (x : TapeWord) :=
    FreshPad.exact_padding (Φ x) (reduces x).1 (A x.length)
      ((room x).trans ((Nat.le_succ _).trans (floor x.length)))
  have quick : InTime (fun x => x) (fun x => encode (Ψ x)) fun x => power b x.length :=
    (timed_bits (ha.trans ap).le pb fast easyA sizeA).congr fun x => FreshPad.encode_pad (Φ x) (A x.length)
  refine ⟨fun x => encode (Ψ x), fun n => 4 * A n + 11, ?_,
    fun x => (info x).2.2.trans (reduces x).2.2, fun x => (info x).2.1, quick⟩
  intro x
  have len : (encode (Ψ x)).length = 4 * A x.length + 11 := (info x).2.1
  refine ⟨⟨⟨padded_shape (reduces x).2.1 (info x).1, ⟨Φ x, A x.length, (reduces x).1, ?_, rfl⟩⟩, ?_⟩, ?_⟩
  · rw [len]
    refine le_trans ?_ (rounded_bounds (D x.length)).1.le
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (rounded_level (D x.length)) 1))
      (Nat.add_le_add_right (room x) 1)
  · refine ⟨2 + ((budget (D x.length)).log2 + 1), ?_⟩
    rw [len,pow_add]
    rfl
  · have h := floor x.length
    have hM : M ≤ D x.length := Nat.le_add_left ..
    change M ≤ (encode (Ψ x)).length
    rw [len]
    omega

theorem sparse_ram_errors {w k : ℕ → ℕ} {R : RAM} {ε : ℝ}
    (pos : 0 < ε) (small : ε < 1 / 3)
    (hR : R.IsUniform) (fits : RAM.InputFits w k) (short : ExponentAtMost w 0) (M C : ℕ) :
    ∃ x : TapeWord, Sparse x ∧ ClosedInput x ∧ M ≤ x.length ∧
      (∃ tail, x = commonPrefix (level x.length) x.length ++ tail ∧
        4*(level x.length+1)*tail.length < x.length) ∧
      ∃ t ≥ C * power (4 / 3 - ε) x.length + C,
        ¬ ((R.run (w x.length) (k x.length) x t).1.val.val % 2 = 1 ↔ x ∈ QBF) := by
  by_contra absent
  apply not_decides_of_fixed (fixed_sparse M) pos small hR fits short
  refine ⟨C, fun x h t late => ?_⟩
  have hx : PaddedImage (level x.length) x := h.1.1.2
  exact Classical.byContradiction fun wrong =>
    absent ⟨x,h.1,hx.closed,h.2,hx.long_prefix.2,t,late,wrong⟩

open Classical in
theorem sparse_textbook_errors {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3)
    (w : ℕ → ℕ) (short : ExponentAtMost w 0) (p : WordRAM.Program) (M C : ℕ) :
    ∃ x : TapeWord, Sparse x ∧ M ≤ x.length ∧
      ¬ p.Outputs (w x.length) (x.map Bool.toNat) []
        [if x ∈ QBF then 1 else 0] (C * power (4 / 3 - ε) x.length + C) := by
  by_contra absent
  obtain ⟨R, c, one, uniform, simulates⟩ := exists_ram_simulating p
  refine not_decides_of_fixed (w := fun n => c * (w n + (n.log2 + c))) (k := fun _ => 1)
    (fixed_sparse M) pos small uniform (fun n => ?_) ?_ ⟨C, fun x h t late => ?_⟩
  · have wide : n.log2 + 1 ≤ c * (w n + (n.log2 + c)) := le_trans (by omega) (Nat.le_mul_of_pos_left _ one)
    have := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos wide)
    dsimp only
    omega
  · simp only [Nat.log2_eq_log_two]
    exact (short.add (ExponentAtMost.id.log.add_const le_rfl c)).const_mul c
  · have out : p.Outputs (w x.length) (x.map Bool.toNat) []
        [if x ∈ QBF then 1 else 0] (C * power (4 / 3 - ε) x.length + C) :=
      Classical.byContradiction fun miss => absent ⟨x,h.1,h.2,miss⟩
    rw [simulates _ x _ t (out.mono late)]
    split <;> simp [*]


#print axioms rounded_bounds
#print axioms rounded_level
#print axioms fixed_sparse
#print axioms sparse_ram_errors
#print axioms sparse_textbook_errors
end SizeDepth.Strict

/-!
# No stopping or totality requirement

On a promised input only the first printed bit matters. The machine
may print extra bits, never halt, and do anything on other inputs.
-/

namespace SizeDepth.Strict
open Complexity Shared GuessedPacking GuessedPacking.Domain
open Classical

theorem sparse_first_bit_errors {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3)
    (P : TuringMachine) (M C : ℕ) :
    ∃ x : TapeWord, Sparse x ∧ M ≤ x.length ∧
      ∀ t ≤ C * power (4 / 3 - ε) x.length + C,
        (P.run x t).output.head? ≠ some (decide (x ∈ QBF)) := by
  obtain ⟨x,⟨hx,large⟩,fail⟩ := partial_errors (fixed_sparse M) pos small (first P) C
  exact ⟨x,hx,large,fun t le printed => fail ((first_bit P x t _ printed).mono le)⟩

#print axioms sparse_first_bit_errors
end SizeDepth.Strict
