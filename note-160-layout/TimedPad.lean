import FreshPadding
import Shared.Complexity.Timed.Counting

/-!
# Time for the raw word operation in FreshPadding

Only the two lengths enter the short binary calculation. The padding
length is then converted to unary in linear output time. The input is a
raw string, with no parsing, truth, or closure assumption.
-/

namespace SizeDepth.GuessedPacking

open Complexity Shared Complexity.Timed

/-- Copy the input except for its first bit. This also works on the empty input. -/
theorem drop_first_in_time :
    InTime (fun x => x) (fun x : List Bool => x.drop 1) List.length := by
  refine InTime.of_prog
    (.pop .input ;; .assign (InTime.self (i := fun x => x)) .input .output) 2 ?_
  intro x
  refine .seq <| .pop <| .assign x.tail (by simp [initial]) ?_
  cases x <;> simp [initial] <;> omega

/-- Turn each unary mark into the two-bit encoding of a zero digit. -/
theorem blocks_in_time :
    InTime (fun x => x) (fun x : List Bool => FreshPad.blocks x.length) List.length := by
  let step (s : List Bool) (_ : Bool) := true :: false :: s
  have fold (x : List Bool) (r : ℕ) :
      x.foldl step (FreshPad.blocks r) = FreshPad.blocks (r + x.length) := by
    induction x generalizing r with
    | nil => rfl
    | cons u x ih =>
      rw [List.foldl_cons, List.length_cons]
      change x.foldl step (true :: false :: FreshPad.blocks r) = _
      rw [← FreshPad.blocks_succ, ih, show r + 1 + x.length = r + (x.length + 1) by omega]
  have result (x : List Bool) : x.foldl step [] = FreshPad.blocks x.length := by
    simpa only [Nat.zero_add,show FreshPad.blocks 0 = [] by rfl] using fold x 0
  refine ((InTime.foldl step [] (fun _ => .push .output false ;; .push .output true) 0
    fun _ s t => .seq (.push (.push (by simp [step] <;> omega)))).congr
      (fun x => (result x).symm)).mono ⟨3, fun x => ?_⟩
  change x.length + (x.foldl step []).length ≤ 3 * x.length + 3
  rw [result, FreshPad.blocks_length]
  omega

/-- A compact binary computation followed by output-linear printing.
The time to print the digits themselves is bounded by the size condition. -/
theorem blocks_of_binary {α : Type} {e : α → Tree} {i : α → List Bool} {T r : α → ℕ}
    (data : InTime i (fun x => (e x).word) T) (number : BTime e r) (value : BigO r T)
    (small : ∀ j : ℕ, BigO (fun x => ((e x).size + 1) ^ j) T) :
    InTime i (fun x => FreshPad.blocks (r x)) T := by
  obtain ⟨digits, hd, eq⟩ := number.exists_digits
  obtain ⟨j, ready⟩ := PTime.inTime (y := fun x => (digits x).reverse) hd.reverse (.size (e := e))
  obtain ⟨write, bound⟩ := ready j le_rfl
  have lengths : BigO (fun x => (digits x).length) T :=
    (small j).mono_left fun x => by simpa only [List.length_reverse] using bound x
  have counts : BigO (fun x => ofDigits (digits x)) T := value.mono_left fun x => (eq x).le
  have marks : InTime i (fun x => List.replicate (r x) true) T :=
    (((data.comp write).comp (inTime_unary.pull digits)).congr
      fun x => by rw [eq x]).mono ((BigO.rfl.add (small j)).add (lengths.add counts))
  exact ((marks.comp (blocks_in_time.pull (fun x => List.replicate (r x) true))).congr
    fun x => by rw [List.length_replicate]).mono (BigO.rfl.add marks.bigO_length)

/-- The codes of the two lengths are short. Binary code length need not
be monotone, so maximize it over the permitted range of values. -/
private theorem length_pair_small {f : List Bool → List Bool} {b : ℝ}
    (hb : 1 ≤ b) (hf : InTime (fun x => x) f fun x => power b x.length) (j : ℕ) :
    BigO (fun x : List Bool =>
      ((enc (Binary.mk x.length, Binary.mk (f x).length)).size + 1) ^ j) fun x => power b x.length := by
  have pos : 0 < b := zero_lt_one.trans_le hb
  have linear : BigO (fun x : List Bool => x.length) fun x => power b x.length :=
    .of_le fun x => le_power hb x.length
  obtain ⟨C, bound⟩ := linear.add hf.bigO_length
  let cap (n : ℕ) := C * power b n + C
  have growth : ExponentAtMost cap b := ((exponentAtMost_power pos).const_mul C).add_const pos.le C
  choose worst within largest using fun n =>
    (Finset.range (cap n + 1)).exists_max_image (fun m => (enc (Binary.mk m)).size) ⟨0, by simp⟩
  simp only [Finset.mem_range_succ_iff] at within largest
  have thin := (growth.of_le within).size_binary
  have cost := (((((thin.add thin).add_const le_rfl 1).add_const le_rfl 1).pow_small j).bigO_power pos)
  refine (cost.comp List.length).mono_left fun x => Nat.pow_le_pow_left ?_ j
  have le : x.length + (f x).length ≤ cap x.length := bound x
  have lu : x.length ≤ cap x.length := (Nat.le_add_right ..).trans le
  have lv : (f x).length ≤ cap x.length := (Nat.le_add_left ..).trans le
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (largest _ _ lu) (largest _ _ lv)) 1) 1

variable {f : List Bool → List Bool} {B : ℕ → ℕ} {p b : ℝ}

/-- No extra logarithmic factor on the number of padding bits is needed.
The formula printer and the output-size bound can use the same budget. -/
theorem timed_bits_of_bigO (hb : 1 ≤ b)
    (hf : InTime (fun x => x) f fun x => power b x.length)
    (easy : BTime enc fun n : Binary ℕ => B n.val) (size : BigO B (power b)) :
    InTime (fun x => x) (fun x => FreshPad.bits (B x.length) (f x)) fun x => power b x.length := by
  let T (x : List Bool) := power b x.length
  let e (x : List Bool) := enc (Binary.mk x.length, Binary.mk (f x).length)
  let r (x : List Bool) := FreshPad.count (B x.length) (f x).length
  have linear : BigO (fun x : List Bool => x.length) T := .of_le fun x => le_power hb x.length
  have pair : InTime (fun x => x) (fun x => (e x).word) T :=
    .node (InTime.length.mono linear) ((hf.comp .length).mono (BigO.rfl.add hf.bigO_length))
  have hn : BTime e fun x => x.length := (PTree.self (e := e)).fst
  have hm : BTime e fun x => (f x).length := (PTree.self (e := e)).snd
  have bound : BTime e fun x => B x.length := easy.pull (fun x : List Bool => ⟨x.length⟩) hn
  have number : BTime e r :=
    (((((BTime.const 4).mulNat bound).addNat (.const 11)).subNat hm).subNat (.const 8)).divNat (.const 2)
  have value : BigO r T :=
    (((size.comp (fun x : List Bool => x.length)).const_mul 4).add (.const 11)).mono_left fun x => by
      dsimp only [r, FreshPad.count]
      omega
  have padding := blocks_of_binary (e := e) pair number value (length_pair_small hb hf)
  have rest : InTime (fun x => x) (fun x => (f x).drop 1) T :=
    (hf.comp (drop_first_in_time.pull f)).mono (BigO.rfl.add hf.bigO_length)
  exact (((InTime.const [true,true,true,false]).append padding).append
    (.const [true,true,false,false,false])).append rest

/-- Entry point for reductions and bounds of exponent p, with positive slack. -/
theorem timed_bits (hp : 1 ≤ p) (pb : p < b)
    (hf : InTime (fun x => x) f fun x => power p x.length)
    (easy : BTime enc fun n : Binary ℕ => B n.val) (size : ExponentAtMost B p) :
    InTime (fun x => x) (fun x => FreshPad.bits (B x.length) (f x)) fun x => power b x.length :=
  timed_bits_of_bigO (hp.trans pb.le)
    (hf.mono (.of_le fun x => power_le_power (zero_lt_one.trans_le hp) pb.le x.length))
    easy (size.bigO_power pb)

#print axioms drop_first_in_time
#print axioms blocks_in_time
#print axioms blocks_of_binary
#print axioms timed_bits_of_bigO
#print axioms timed_bits

end SizeDepth.GuessedPacking
