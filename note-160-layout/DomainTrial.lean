import SizeDepth.RAM.LowerBound
import SlotsMachine

/-!
# Sampling a uniform RAM with two arbitrary layout parameters

This adaptation of note 160's RAM/Composition.lean and RAM/LowerBound.lean
at a9d52cd52f439085d5bcb306a8c318cd258878e9 drops the construction
hypotheses for both the width and the number of input bits in a word.
The simulated processor is required to answer only on a specified
set of inputs. Its behavior on every other input is unrestricted.

Two input fields propose the layout. Both proposals are at most the
original input length, which is available in binary. Only the width
actually passed to the RAM needs to fit a short unary bound. We cap
the proposed width at the auxiliary pad and the proposed packing at
that capped width. Thus the verdict on incorrect guesses may depend
on the pad. The uniform formula is built before fixing its size.
-/

namespace SizeDepth.GuessedPacking.Domain

open Complexity Shared Filter

/-- The machine has no timing or correctness obligations off the promise. -/
def DecidesOn (Good : List Bool → Prop) (R : RAM) (w k : ℕ → ℕ) (T : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ x : List Bool, Good x → ∀ t ≥ C * T x.length + C,
    (R.run (w x.length) (k x.length) x t).1.val.val % 2 = 1 ↔ x ∈ QBF

variable {Good : List Bool → Prop}
variable {R : RAM} {a b c q : ℝ}

/-- The guesses themselves need only a *binary* upper bound. The cost of
the actual RAM simulation depends on the capped width in unary. -/
theorem quick_after_fields {Ω : Type} {e : Ω → Tree} {x y : Ω → List Bool}
    {H W K d t : Ω → ℕ} (hR : R.IsUniform) (hy : Prints e x y H)
    (hm : Prints e x (fun ω => encode (Binary.mk (y ω).length)) H)
    (hw : Prints e x (fun ω => encode (Binary.mk (W ω))) H)
    (hk : Prints e x (fun ω => encode (Binary.mk (K ω))) H)
    (lw : ∀ ω, W ω ≤ (x ω).length) (lk : ∀ ω, K ω ≤ (x ω).length)
    (hd : PTime e d) (ht : BTime e t) (lt : ∀ ω, t ω < H ω ^ 4) :
    Quick e (fun ω => (R.run (min (W ω) (d ω)) (min (K ω) (min (W ω) (d ω)))
      (y ω) (t ω)).1.val.val % 2 = 1) x fun ω => H ω ^ 3 := by
  have length (ω) : (y ω).length ≤ H ω ^ 4 :=
    let ⟨_, run⟩ := hy.machine
    let ⟨_, lt, out⟩ := run ω
    out.length_le.trans lt.le
  let accepts (ω) (m w k : ℕ) : Prop :=
    (R.run (min w (d ω)) (min k (min w (d ω))) ((y ω).takeD m false) (t ω)).1.val.val % 2 = 1
  refine Quick.congr (P := fun ω => accepts ω (y ω).length (W ω) (K ω)) ?_ fun ω => by
    dsimp only [accepts]
    rw [List.takeD_eq_take _ le_rfl, List.take_length]
  refine hm.guess (fun ω m => accepts ω m (W ω) (K ω)) (hy.bound.powNat (.const 4)) length ?_
  refine hw.weaken.guess (fun p w => accepts p.1 p.2.val w (K p.1)) hy.length.weaken (fun p => lw p.1) ?_
  refine hk.weaken.weaken.guess (fun p k => accepts p.1.1 p.1.2.val p.2.val k) hy.length.weaken.weaken
    (fun p => lk p.1.1) ?_
  exact hR.quick_takeD hy.weaken.weaken.weaken (fun _ => min_le_right ..) (fun p => lt p.1.1.1)
    (by polytime) (by polytime) (by polytime) ht.weaken.weaken.weaken

/-- The output of the game may depend on the chosen pad. Select a pad
only after the polynomial overhead of the game is known. -/
theorem schedule {u : List Bool → ℕ} {g : ℕ → ℕ} {P : Padded u → Prop}
    (short : ∀ δ > 0, BigO u fun x => power δ x.length) (hg : ExponentAtMost g q)
    (quick : Quick Padded.data P (·.input) fun ω => g ω.input.length) (hq : 0 < q)
    (lt : q < b) (hb : 1 ≤ b) :
    ∃ lift : List Bool → Padded u, (∀ x, (lift x).input = x) ∧
      {x | P (lift x)} ∈ ATIME (power b) := by
  obtain ⟨j, game⟩ := quick.atime
  obtain ⟨δ, pos, tiny⟩ : ∃ δ > 0, (j + 1) * δ = b - q :=
    ⟨(b - q) / (j + 1), div_pos (sub_pos.2 lt) (by positivity), mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨d, hd, thin, exceeds⟩ := exists_easy_root (b := δ) 1 Nat.one_pos (half_pos pos).le (by push_cast; linarith)
  obtain ⟨D, wide⟩ := (exceeds (short _ (half_pos pos))).exists
  have linear : BigO (fun n => n) (power b) := .of_le (le_power hb)
  have unary := inTime_pad (g := fun n => D * d n) (b := b) ((BTime.const D).mulNat hd) (thin.const_mul D) pos.le
    (by linarith [mul_nonneg j.cast_nonneg pos.le]) hb
  have size : ExponentAtMost (fun n => (enc (Binary.mk n)).size + (enc (D * d n)).size + 1 + 1) δ := by
    simp only [size_enc_nat]
    have pad := ((thin.const_mul D).const_mul 2).add_const pos.le 1
    exact (((ExponentAtMost.id.size_binary.mono pos.le).add pad).add_const pos.le 1).add_const pos.le 1
  have time := linear.add (((hg.add_const hq.le 1).mul (size.pow j)).bigO_power (b := b) (by linarith))
  let lift : List Bool → Padded u := fun x => ⟨x, D * d x.length, by simpa using (wide x).le⟩
  exact ⟨lift, fun _ => rfl, game lift (power b) (fun _ => rfl)
    (.node (InTime.length.mono (linear.comp _)) unary) (time.comp List.length)⟩

variable {f : List Bool → List Bool} {w k : ℕ → ℕ} {W K : List Bool → ℕ}

/-- One formula is correct on promised images with simultaneous matches, at every pad large
enough for the true width. On other inputs it runs a bounded simulation. -/
theorem quick_of_fields (hR : R.IsUniform) (fits : RAM.InputFits w k)
    (decides : DecidesOn Good R w k (power c))
    (hf : InTime (fun x => x) f fun x => power a x.length)
    (hW : InTime (fun x => x) (fun x => encode (Binary.mk (W x))) fun x => power a x.length)
    (hK : InTime (fun x => x) (fun x => encode (Binary.mk (K x))) fun x => power a x.length)
    (lw : ∀ x, W x ≤ x.length) (lk : ∀ x, K x ≤ x.length)
    (hc : 1 ≤ c) (ha : 0 < a) (lt : c * a < 4 * q) :
    ∃ (H : ℕ → ℕ) (P : Padded (fun x => w (f x).length) → Prop),
      ExponentAtMost H q ∧ (Quick Padded.data P (·.input) fun ω => H ω.input.length ^ 3) ∧
      ∀ ω, Good (f ω.input) → W ω.input = w (f ω.input).length → K ω.input = k (f ω.input).length →
        (P ω ↔ f ω.input ∈ QBF) := by
  obtain ⟨r, above, below⟩ := exists_between lt
  have first : a < r := (le_mul_of_one_le_left ha.le hc).trans_lt above
  obtain ⟨H, hH, small, exceeds⟩ := exists_easy_root (b := q) 4 (by decide) (ha.trans first).le (by simpa using below)
  let e := Padded.data (w := fun x => w (f x).length)
  have hn : BTime e fun ω => ω.input.length := (PTree.self (e := e)).fst
  have pad : PTime e fun ω => ω.pad := (PTree.self (e := e)).snd
  have root (C : ℕ) : BTime e fun ω => C * H ω.input.length :=
    (BTime.const C).mulNat (hH.pull (fun ω : Padded _ => ⟨ω.input.length⟩) hn)
  have prints {y} (h : InTime (fun x => x) y fun x => power a x.length) :
      ∀ᶠ C in atTop, Prints e (·.input) (fun ω => y ω.input) fun ω => C * H ω.input.length := by
    obtain ⟨M, d, out⟩ := h
    have time := ((BigO.of_le fun x : List Bool => power_le_power ha first.le x.length).const_mul d).add (.const d)
    exact (exceeds time).mono fun C lt => ⟨⟨M, fun ω => ⟨_, lt ω.input, out ω.input⟩⟩, hn, root C⟩
  have length := prints ((hf.comp .length).mono (BigO.rfl.add hf.bigO_length))
  obtain ⟨d, answer⟩ := decides
  have second := bigO_comp_length (exponentAtMost_power (zero_lt_one.trans_le hc)) hf (zero_le_one.trans hc) ha above
  have time := exceeds ((second.const_mul d).add (.const d))
  obtain ⟨C, time, output, length, hw, hk⟩ :=
    (time.and <| (prints hf).and <| length.and <| (prints hW).and (prints hK)).exists
  have last : BTime e fun ω => (C * H ω.input.length) ^ 4 - 1 :=
    ((root C).powNat (.const 4)).subNat (.const 1)
  have quick := quick_after_fields (y := fun ω : Padded _ => f ω.input)
    (W := fun ω => W ω.input) (K := fun ω => K ω.input) hR output length hw hk
    (fun ω => lw ω.input) (fun ω => lk ω.input) pad last fun ω => Nat.sub_one_lt_of_lt (time ω.input)
  refine ⟨fun n => C * H n, _, small.const_mul C, quick, ?_⟩
  intro ω closed goodW goodK
  change (R.run (min (W ω.input) ω.pad) (min (K ω.input) (min (W ω.input) ω.pad))
    (f ω.input) ((C * H ω.input.length) ^ 4 - 1)).1.val.val % 2 = 1 ↔ _
  rw [goodW, goodK, min_eq_left ω.enough, min_eq_left (fits _).2.1]
  exact answer (f ω.input) closed _ (Nat.le_sub_one_of_lt (time ω.input))

/-- The total alternating language may be inaccurate on unpromised images and mismatched guesses.
Its time bound holds on all strings. -/
theorem atime_of_fields (hR : R.IsUniform) (fits : RAM.InputFits w k)
    (short : ExponentAtMost w 0) (decides : DecidesOn Good R w k (power c))
    (hf : InTime (fun x => x) f fun x => power a x.length)
    (hW : InTime (fun x => x) (fun x => encode (Binary.mk (W x))) fun x => power a x.length)
    (hK : InTime (fun x => x) (fun x => encode (Binary.mk (K x))) fun x => power a x.length)
    (lw : ∀ x, W x ≤ x.length) (lk : ∀ x, K x ≤ x.length)
    (hc : 1 ≤ c) (ha : 0 < a) (hb : 1 ≤ b) (lt : 3 / 4 * c * a < b) :
    (∃ Z : Lang, Z ∈ ATIME (power b) ∧ ∀ x : List Bool, Good (f x) →
      W x = w (f x).length → K x = k (f x).length → (x ∈ Z ↔ f x ∈ QBF)) ∧
    (∃ Z : Lang, Z ∈ ATIME (power b) ∧ ∀ x : List Bool, Good (f x) →
      W x = w (f x).length → K x = k (f x).length → (x ∈ Z ↔ f x ∉ QBF)) := by
  obtain ⟨q, above, below⟩ : ∃ q, c * a / 4 < q ∧ q < b / 3 := exists_between (by linarith)
  obtain ⟨H, P, small, quick, agree⟩ :=
    quick_of_fields (W := W) (K := K) (q := q) hR fits decides hf hW hK lw lk hc ha (by linarith)
  have words (δ : ℝ) (pos : δ > 0) := bigO_comp_length (b := δ) short hf le_rfl ha (by linarith)
  have pos : 0 < (3 : ℕ) * q := by push_cast; linarith [mul_pos (zero_lt_one.trans_le hc) ha]
  have smallCost : (3 : ℕ) * q < b := by push_cast; linarith
  constructor
  · obtain ⟨lift, orig, fast⟩ := schedule words (small.pow 3) quick pos smallCost hb
    refine ⟨_, fast, fun x => ?_⟩
    have h := agree (lift x)
    rw [orig x] at h
    exact h
  · obtain ⟨lift, orig, fast⟩ := schedule words (small.pow 3) quick.not pos smallCost hb
    refine ⟨_, fast, fun x closed goodW goodK => ?_⟩
    have h := agree (lift x)
    rw [orig x] at h
    exact not_congr (h closed goodW goodK)

theorem chunk_length (bit : Bool) (i : ℕ) (x : List Bool) :
    (SlotsMachine.chunk bit i x).length ≤ x.length := by
  induction x generalizing i with
  | nil => simp [SlotsMachine.chunk]
  | cons c x ih =>
    rw [SlotsMachine.chunk]
    split
    · split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> have := ih i <;> omega
    · split
      · simp
      · exact Nat.le_trans (ih _) (Nat.le_succ _)

theorem print_field (bit : Bool) (i : ℕ) (ha : 1 ≤ a) :
    InTime (fun x => x)
      (fun x => encode (Binary.mk (SlotsMachine.chunk bit i x.reverse).length)) fun x => power a x.length := by
  have raw : InTime (fun x => x) (fun x => SlotsMachine.chunk bit i x.reverse) List.length :=
    ⟨SlotsMachine.machine bit i, 2, SlotsMachine.linear bit i⟩
  have reader : InTime (fun x => x) (fun x => SlotsMachine.chunk bit i x.reverse) fun x => power a x.length :=
    raw.mono (BigO.of_le fun x => le_power ha x.length)
  exact (reader.comp .length).mono (BigO.rfl.add reader.bigO_length)

/-- Round i uses two fields counted from the end. No procedure for computing
the correct layout is assumed or used. The parameters W,K are proposals. -/
theorem atime_of_slots (bit : Bool) (i : ℕ) (hR : R.IsUniform) (fits : RAM.InputFits w k)
    (short : ExponentAtMost w 0) (decides : DecidesOn Good R w k (power c))
    (hf : InTime (fun x => x) f fun x => power a x.length)
    (hc : 1 ≤ c) (ha : 1 ≤ a) (hb : 1 ≤ b) (lt : 3 / 4 * c * a < b) :
    ∃ Z : Lang, Z ∈ ATIME (power b) ∧ ∀ x : List Bool, Good (f x) →
      (SlotsMachine.chunk bit (2*i) x.reverse).length = w (f x).length →
      (SlotsMachine.chunk bit (2*i+1) x.reverse).length = k (f x).length → (x ∈ Z ↔ f x ∈ QBF) := by
  have bound (j : ℕ) (x : List Bool) : (SlotsMachine.chunk bit j x.reverse).length ≤ x.length :=
    (chunk_length bit j x.reverse).trans_eq List.length_reverse
  exact (atime_of_fields (W := fun x => (SlotsMachine.chunk bit (2*i) x.reverse).length)
    (K := fun x => (SlotsMachine.chunk bit (2*i+1) x.reverse).length) hR fits short decides hf
    (print_field bit _ ha) (print_field bit _ ha) (bound _) (bound _) hc (zero_lt_one.trans_le ha) hb lt).1

/-- The opposing answer uses the negated uniform formula. No closure
assumption on the target class is needed. -/
theorem atime_of_slots_not (bit : Bool) (i : ℕ) (hR : R.IsUniform) (fits : RAM.InputFits w k)
    (short : ExponentAtMost w 0) (decides : DecidesOn Good R w k (power c))
    (hf : InTime (fun x => x) f fun x => power a x.length)
    (hc : 1 ≤ c) (ha : 1 ≤ a) (hb : 1 ≤ b) (lt : 3 / 4 * c * a < b) :
    ∃ Z : Lang, Z ∈ ATIME (power b) ∧ ∀ x : List Bool, Good (f x) →
      (SlotsMachine.chunk bit (2*i) x.reverse).length = w (f x).length →
      (SlotsMachine.chunk bit (2*i+1) x.reverse).length = k (f x).length → (x ∈ Z ↔ f x ∉ QBF) := by
  have bound (j : ℕ) (x : List Bool) : (SlotsMachine.chunk bit j x.reverse).length ≤ x.length :=
    (chunk_length bit j x.reverse).trans_eq List.length_reverse
  exact (atime_of_fields (W := fun x => (SlotsMachine.chunk bit (2*i) x.reverse).length)
    (K := fun x => (SlotsMachine.chunk bit (2*i+1) x.reverse).length) hR fits short decides hf
    (print_field bit _ ha) (print_field bit _ ha) (bound _) (bound _) hc (zero_lt_one.trans_le ha) hb lt).2

#print axioms quick_after_fields
#print axioms schedule
#print axioms quick_of_fields
#print axioms atime_of_fields
#print axioms chunk_length
#print axioms print_field
#print axioms atime_of_slots
#print axioms atime_of_slots_not

end SizeDepth.GuessedPacking.Domain
