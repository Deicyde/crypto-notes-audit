import StrictReduction
import Thin
import SizeDepth.LowerBound

/-!
# The strict three-literal promise, including a vanishing variable fraction

The old linear-time language separation suffices for multitape machines.
For both RAM models, width and packing may be arbitrary subject to the
stated size and fit requirements. The prefix begins with an existential.
-/

namespace SizeDepth.Strict
open Complexity Shared GuessedPacking GuessedPacking.Domain

def Restricted (x : TapeWord) : Prop :=
  ∃ Φ : QuantifiedFormula, Φ.IsClosed ∧ (∀ C ∈ Φ.2, C.length ≤ 3) ∧
    (∃ v q, Φ.1 = (false,v) :: q) ∧ Φ.1.IsChain (fun p r => p.1 ≠ r.1) ∧ encode Φ = x

def Promise (x : TapeWord) : Prop := Restricted x ∧ Thin x

theorem padded_shape {Φ : QuantifiedFormula} {B : ℕ} (ready : Ready Φ)
    (hc : (FreshPad.pad Φ B).IsClosed) : Restricted (encode (FreshPad.pad Φ B)) := by
  obtain ⟨⟨q,eq⟩,hw⟩ := ready
  refine ⟨_,hc,hw,⟨_,_,rfl⟩,?_,rfl⟩
  change ((false,FreshPad.name (FreshPad.count B (encode Φ).length)) :: Φ.1).IsChain _
  rw [eq]
  exact alt_prepend _ _

theorem ready_reduction {Y : Lang} {a d : ℝ} (hY : Y ∈ ATIME (power a))
    (ha : 1 ≤ a) (ad : a < d) :
    ∃ Φ : TapeWord → QuantifiedFormula,
      (∀ x, (Φ x).IsClosed ∧ Ready (Φ x) ∧ (encode (Φ x) ∈ QBF ↔ x ∈ Y)) ∧
      InTime (fun x => x) (fun x => encode (Φ x)) fun x => power d x.length := by
  obtain ⟨c, ac, cd⟩ := exists_between ad
  obtain ⟨T, quick, above, below⟩ := exists_between_powers (by linarith) ac
  have major (n) : power a n ≤ T n := (Nat.le_add_right ..).trans (above n)
  have long (n) : n ≤ T n := (le_power ha n).trans (major n)
  obtain ⟨Φ, k, reduces, prints⟩ :=
    narrow_reduction (ATIME_subset_of_bigO (.of_le major) hY) (constructibleIn_of_btime quick long) long
  exact ⟨Φ, reduces, prints.mono (((below.mul_small (below.log.pow_small k)).bigO_power cd).comp List.length)⟩

theorem fixed_strict (M : ℕ) : FixedReductions (fun x => Promise x ∧ M ≤ x.length) := by
  intro a b ha ab Y hY
  obtain ⟨p, ap, pb⟩ := exists_between ab
  obtain ⟨d, ad, dp⟩ := exists_between ap
  obtain ⟨Φ, reduces, prints⟩ := ready_reduction hY ha.le ad
  have hd := ha.trans ad
  obtain ⟨B, easy, bound, _, size⟩ := padding_schedule prints hd.le dp
  have fast : InTime (fun x => x) (fun x => encode (Φ x)) fun x => power p x.length :=
    prints.mono (.of_le fun x => power_le_power (zero_lt_one.trans hd) dp.le x.length)
  let D (n : ℕ) := B n + M
  let A (n : ℕ) := budget (D n)
  have easyD : BTime enc fun n : Binary ℕ => D n.val := easy.addNat (.const M)
  have easyA : BTime enc fun n : Binary ℕ => A n.val :=
    ((BTime.const 16).mulNat (easyD.log2.btime.addNat (.const 1))).mulNat (easyD.addNat (.const 1))
  have hp := (zero_lt_one.trans (ha.trans ap)).le
  have sizeD : ExponentAtMost D p := size.add_const hp M
  have sizeA : ExponentAtMost A p := by
    have small : ExponentAtMost (fun n => 16 * ((D n).log2 + 1)) 0 := by
      simpa only [Nat.log2_eq_log_two] using (sizeD.log.add_const le_rfl 1).const_mul 16
    apply ((sizeD.add_const hp 1).mul_small small).of_le
    intro n
    dsimp only [A, budget]
    rw [mul_comm]
  have floor (n) : D n + 1 ≤ A n :=
    Nat.le_mul_of_pos_left _ (by omega : 0 < 16 * ((D n).log2 + 1))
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
  refine ⟨⟨padded_shape (reduces x).2.1 (info x).1, ⟨Φ x, A x.length, (reduces x).1, ?_, rfl⟩⟩, ?_⟩
  · rw [len]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (budget_level _) 1))
      (Nat.add_le_add_right (room x) 1)
  · have h := floor x.length
    have hM : M ≤ D x.length := Nat.le_add_left ..
    change M ≤ (encode (Ψ x)).length
    rw [len]
    omega

theorem ram_errors {w k : ℕ → ℕ} {R : RAM} {ε : ℝ}
    (pos : 0 < ε) (small : ε < 1 / 3)
    (hR : R.IsUniform) (fits : RAM.InputFits w k) (short : ExponentAtMost w 0) (M C : ℕ) :
    ∃ x : TapeWord, Promise x ∧ ClosedInput x ∧ M ≤ x.length ∧
      (∃ tail, x = commonPrefix (level x.length) x.length ++ tail ∧
        4*(level x.length+1)*tail.length < x.length) ∧
      ∃ t ≥ C * power (4 / 3 - ε) x.length + C,
        ¬ ((R.run (w x.length) (k x.length) x t).1.val.val % 2 = 1 ↔ x ∈ QBF) := by
  by_contra absent
  apply not_decides_of_fixed (fixed_strict M) pos small hR fits short
  refine ⟨C, fun x h t late => ?_⟩
  have hx : PaddedImage (level x.length) x := h.1.2
  exact Classical.byContradiction fun wrong =>
    absent ⟨x,h.1,hx.closed,h.2,hx.long_prefix.2,t,late,wrong⟩

open Classical in
theorem textbook_errors {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3)
    (w : ℕ → ℕ) (short : ExponentAtMost w 0) (p : WordRAM.Program) (M C : ℕ) :
    ∃ x : TapeWord, Promise x ∧ M ≤ x.length ∧
      ¬ p.Outputs (w x.length) (x.map Bool.toNat) []
        [if x ∈ QBF then 1 else 0] (C * power (4 / 3 - ε) x.length + C) := by
  by_contra absent
  obtain ⟨R, c, one, uniform, simulates⟩ := exists_ram_simulating p
  refine not_decides_of_fixed (w := fun n => c * (w n + (n.log2 + c))) (k := fun _ => 1)
    (fixed_strict M) pos small uniform (fun n => ?_) ?_ ⟨C, fun x h t late => ?_⟩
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


/-- The multitape machine may give any answers outside the promise. It
has the time bound on all inputs, as required by the DTIME definition. -/
theorem multitape {Q : Lang} (agree : ∀ x, Promise x → (x ∈ Q ↔ x ∈ QBF))
    {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3) : Q ∉ DTIME (power (4 / 3 - ε)) := by
  intro fast
  refine (alternating_linear_time (ε / 2) (by linarith) (by linarith)).2 fun L hL => ?_
  have elevated : L ∈ ATIME (power (1 + ε / 8)) :=
    ATIME_subset_of_bigO (.of_le (le_power (by linarith))) hL
  obtain ⟨f,_,promised,reduction,_,prints⟩ :=
    fixed_strict 0 (1 + ε / 8) (1 + ε / 4) (by linarith) (by linarith) L elevated
  have reduces (x) : f x ∈ Q ↔ x ∈ L := (agree _ (promised x).1).trans (reduction x)
  obtain ⟨c,short⟩ := prints.bigO_length
  rw [← Set.ext (a := f ⁻¹' Q) reduces]
  exact (prints.mono (.of_le fun _ => power_le_power (by linarith) (by linarith) _)).preimage_mem_DTIME
    (S := fun n => c * power (1 + ε / 4) n + c) short
    (((exponentAtMost_power (by linarith)).const_mul c).add_const (by linarith) c) (by linarith) fast (by linarith)
    (by nlinarith)

#print axioms padded_shape
#print axioms ready_reduction
#print axioms fixed_strict
#print axioms ram_errors
#print axioms textbook_errors
#print axioms multitape
end SizeDepth.Strict
