import Std
import Shared.Complexity.Definitions.TuringMachine
import Shared.Complexity.Definitions.WordRAM
import RamChecks

/- Standalone check. The imported machines are unmodified. The two
   statements that define decision, the introduction's computer and its
   interpreter, and both formats are extracted from note 162 by replay.sh.
   The declarations below replace Mathlib notation and utilities. Only
   packed inputs of width one are evaluated in the separation theorem.
   The positive one-instruction program never reads memory. -/
notation "ℕ" => Nat
def Function.update {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) : α → β :=
  fun x => if x = a then v else f x
abbrev Complexity.Lang := List Bool → Prop
instance : Membership (List Bool) Complexity.Lang := ⟨fun P x => P x⟩
def Nat.ofBits {w : Nat} (f : Fin w → Bool) : Nat := (BitVec.ofBoolListLE (List.ofFn f)).toNat
def ceilDiv (n w : Nat) : Nat := (n + w - 1) / w
infixl:70 " ⌈/⌉ " => ceilDiv

namespace RamSpace

open Complexity

/-! ## Turing machines -/

/-- The string `1ⁿ0`. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]
/-- On the input `x`, the Turing machine halts with the output `y` and stays within the space `s`. -/
def OutputsInSpace (T : TuringMachine) (x y : List Bool) (s : ℕ) : Prop :=
  (∃ time, T.Outputs x y time) ∧ T.UsesSpace x s
abbrev Word (w : ℕ) : Type := BitVec w

/-- The `w` bits of a word. The first is the least significant. -/
def wordBits {w : ℕ} (u : Word w) : List Bool := (List.range w).map u.getLsbD
/-- The two usual ways to present a string of bits to a program. -/
inductive InputFormat
  /-- One bit in each word. -/
  | bitwise
  /-- The length of the string, and then `w` bits in each word, of which the first is the least significant. -/
  | packed

def InputFormat.words (w : ℕ) (x : List Bool) : InputFormat → List ℕ
  | bitwise => x.map Bool.toNat
  | packed => x.length :: (List.range (x.length ⌈/⌉ w)).map fun i => Nat.ofBits fun j : Fin w => x.getD (i * w + j) false

open Classical in
/-- With words of `w(n) ≥ log n` bits, the program halts within `t(n)` steps and prints 1 if its input is in `K` and 0 if
not. It is deterministic: its stream of random words is empty. -/
def ProgramDecides (p : WordRAM.Program) (format : InputFormat) (w : ℕ → ℕ) (K : Lang) (t : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ w n ∧ n ≤ 2 ^ w n) ∧
    ∀ x, p.Outputs (w x.length) (format.words (w x.length) x) [] [(decide (x ∈ K)).toNat] (t x.length)

end RamSpace

namespace RamSpace.AnyOperations
open Complexity
/-- An operation on `k` words. One Turing machine computes it for all word lengths `w`, in space `O(w)`. A constant is an
operation on no words. -/
structure Operation (k : ℕ) where
  eval {w : ℕ} : (Fin k → Word w) → Word w
  small : ∃ (T : TuringMachine) (c : ℕ), ∀ (w : ℕ) (u : Fin k → Word w),
    OutputsInSpace T (unary w ++ (List.ofFn u).flatMap wordBits) (wordBits (eval u)) (c * w + c)

/-- Here `d`, `a` and `b` are names of registers. -/
inductive Instruction
  /-- `d := o(a₁, …, aₖ)` -/
  | apply {k : ℕ} (o : Operation k) (d : ℕ) (a : Fin k → ℕ)
  /-- `d := memory[a]` -/
  | load (d a : ℕ)
  /-- `memory[a] := b` -/
  | store (a b : ℕ)
  /-- Append `a` to the output. -/
  | print (a : ℕ)
  /-- Go to the instruction with the number `target` if `a = 0`. -/
  | jumpIfZero (a target : ℕ)

structure Config (w : ℕ) where
  /-- The number of the next instruction. -/
  pc : ℕ
  reg : ℕ → Word w
  mem : Word w → Word w
  output : List (Word w)

/-- Write `v` to the register `d` and go to the next instruction. -/
def Config.assign {w : ℕ} (c : Config w) (d : ℕ) (v : Word w) : Config w :=
  { c with pc := c.pc + 1, reg := Function.update c.reg d v }

def Instruction.exec {w : ℕ} (c : Config w) : Instruction → Config w
  | apply o d a => c.assign d (o.eval fun i => c.reg (a i))
  | load d a => c.assign d (c.mem (c.reg a))
  | store a b => { c with pc := c.pc + 1, mem := Function.update c.mem (c.reg a) (c.reg b) }
  | print a => { c with pc := c.pc + 1, output := c.output ++ [c.reg a] }
  | jumpIfZero a target => { c with pc := if c.reg a = 0 then target else c.pc + 1 }

/-- At the start the memory holds the input `x`, with `b` bits in each cell, and then zeros. The registers 0 and 1 hold the low
and the high word of the length of `x`, which may be as large as `2 ^ w`. -/
def Config.start (w b : ℕ) (x : List Bool) : Config w where
  pc := 0
  reg r := .ofNat w ([x.length, x.length / 2 ^ w].getD r 0)
  mem α := .ofNat w (Nat.ofBits fun j : Fin b => x.getD (α.toNat * b + j) false)
  output := []

/-- A program, with a word length `w(n) ≥ log n`. -/
structure Computer where
  program : List Instruction
  w : ℕ → ℕ
  one_le : ∀ n, 1 ≤ w n
  le_two_pow : ∀ n, n ≤ 2 ^ w n
  /-- Whether a cell holds `w` bits of the input or just one. -/
  packed : Bool

namespace Computer

/-- The configuration after `t` steps on the input `x`. The program halts when it runs or jumps past its last instruction. -/
def run (C : Computer) (x : List Bool) : (t : ℕ) → Config (C.w x.length)
  | 0 => .start _ (if C.packed then C.w x.length else 1) x
  | t + 1 =>
    let c := C.run x t
    match C.program[c.pc]? with
    | some i => i.exec c
    | none => c

/-- On the input `x`, the program halts within `t` steps, and it has printed the words `y`. -/
def Outputs (C : Computer) (x : List Bool) (y : List (Word (C.w x.length))) (t : ℕ) : Prop :=
  C.program.length ≤ (C.run x t).pc ∧ (C.run x t).output = y

open Classical in
def Decides (C : Computer) (K : Lang) (t : ℕ → ℕ) : Prop := ∀ x, C.Outputs x [if x ∈ K then 1 else 0] (t x.length)

end Computer

end RamSpace.AnyOperations

namespace WidthSeparation
open Complexity WordRAM RamSpace

/-- A floor of m bits until the first address space is full, then
    the usual width. This schedule is logarithmic for fixed m. -/
def width (m n : Nat) := if n ≤ 2^m then m else n.log2 + 1

theorem admissible (m : Nat) (hm : 0 < m) (n : Nat) :
    1 ≤ width m n ∧ n ≤ 2 ^ width m n ∧ width m n ≤ m + n.log2 + 1 := by
  unfold width
  split
  · omega
  · exact ⟨by omega, Nat.le_of_lt Nat.lt_log2_self, by omega⟩

theorem high_word (m n : Nat) :
    n / 2 ^ width m n = if n = 2^m then 1 else 0 := by
  unfold width
  split
  · split
    · subst n; exact Nat.div_self (Nat.two_pow_pos _)
    · exact Nat.div_eq_of_lt (by omega)
  · rw [Nat.div_eq_of_lt Nat.lt_log2_self, ite_eq_right (by omega)]

def chosenLength (m : Nat) : Lang := fun x => x.length = 2 ^ m

def pointer (m : Nat) (hm : 0 < m) (packed : Bool) : AnyOperations.Computer where
  program := [.print 1]
  w := width m
  one_le n := (admissible m hm n).1
  le_two_pow n := (admissible m hm n).2.1
  packed := packed

/-- This is the paper's introduction model, for either layout. -/
theorem one_instruction (m : Nat) (hm : 0 < m) (packed : Bool) :
    (pointer m hm packed).Decides (chosenLength m) (fun _ => 1) := by
  classical
  intro x
  constructor
  · exact Nat.le_refl _
  · change [BitVec.ofNat (width m x.length) (x.length / 2 ^ width m x.length)] =
      [if x ∈ chosenLength m then 1 else 0]
    rw [high_word]
    by_cases h : x.length = 2^m
    · rw [ite_eq_left h, ite_eq_left (show x ∈ chosenLength m from h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (show x ∉ chosenLength m from h)]
      rfl

theorem stopped {p : Program} {w : Nat} {x r : List Nat} {t : Nat}
    (h : p.length ≤ (p.run w x r t).pc) (d : Nat) :
    p.run w x r (t + d) = p.run w x r t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Program.run, ih, List.getElem?_eq_none h]

theorem cannot_split {p : Program} {w : Nat} {x y : List Nat}
    (same : ∀ t, p.run w x [] t = p.run w y [] t) {s t : Nat}
    (a : p.Outputs w x [] [0] s) (b : p.Outputs w y [] [1] t) : False := by
  have eq := same (s+t)
  rw [stopped a.1 t, Nat.add_comm, stopped b.1 s] at eq
  have e := congrArg Config.output eq
  rw [a.2, b.2] at e
  contradiction

private theorem empty_reject {m : Nat} {p : Program} {t : Nat → Nat} {f : InputFormat}
    (h : ProgramDecides p f (width m) (chosenLength m) t) :
    p.Outputs m (f.words m []) [] [0] (t 0) := by
  classical
  have d := h.2 []
  have e : ([] : List Bool) ∉ chosenLength m := Nat.ne_of_lt (Nat.two_pow_pos _)
  simpa only [List.length_nil, width, ite_eq_left (Nat.zero_le _), decide_eq_false e,
    Bool.toNat_false] using d

private theorem zeros_accept {m : Nat} {p : Program} {t : Nat → Nat} {f : InputFormat}
    (h : ProgramDecides p f (width m) (chosenLength m) t) :
    p.Outputs m (f.words m (List.replicate (2^m) false)) [] [1] (t (2^m)) := by
  classical
  have d := h.2 (List.replicate (2^m) false)
  have e : List.replicate (2^m) false ∈ chosenLength m := List.length_replicate
  simpa only [List.length_replicate, width, ite_eq_left (Nat.le_refl _), decide_eq_true e,
    Bool.toNat_true] using d

/-- No time function helps. The two runs need not be assigned the same deadline. -/
theorem bitwise_impossible (m : Nat) (p : Program) (t : Nat → Nat) :
    ¬ ProgramDecides p .bitwise (width m) (chosenLength m) t := by
  intro h
  apply cannot_split _ (empty_reject h) (zeros_accept h)
  simpa only [InputFormat.words, List.map_replicate, Bool.toNat_false, List.map_nil] using
    RamReview.bitwise_collision m p []

/-- At m=1 the empty input and 00 also collide in packed mode. -/
theorem packed_impossible (p : Program) (t : Nat → Nat) :
    ¬ ProgramDecides p .packed (width 1) (chosenLength 1) t := by
  intro h
  apply cannot_split _ (empty_reject h) (zeros_accept h)
  change ∀ k, p.run 1 [0] [] k = p.run 1 [2,0,0] [] k
  exact RamReview.same_run (w := 1) (x := [0]) (y := [2,0,0]) ⟨rfl, by decide⟩ p []

theorem both_layouts (f : InputFormat) (p : Program) (t : Nat → Nat) :
    ¬ ProgramDecides p f (width 1) (chosenLength 1) t := by
  cases f
  · exact bitwise_impossible 1 p t
  · exact packed_impossible p t

#print axioms admissible
#print axioms one_instruction
#print axioms bitwise_impossible
#print axioms both_layouts
end WidthSeparation

namespace WidthSeparation
open Complexity RamSpace RamReview

/-- At width at least two the whole packed array, including the header,
    fits, even if the numerical value in that header wraps to zero. -/
theorem packed_arrays_fit {w : Nat} (hw : 2 ≤ w) (x : List Bool) (ok : x.length ≤ 2^w) :
    (InputFormat.words w x .packed).length < 2^w := by
  simp only [InputFormat.words, List.length_cons, List.length_map, List.length_range, ceilDiv]
  have four : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have lim : (x.length + w - 1) / w < 2^w - 1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).2
    have twice : (2^w-2) * 2 ≤ (2^w-2) * w := Nat.mul_le_mul_left _ hw
    have e : (2^w-1)*w = (2^w-2)*w+w := by
      have eqN : Nat.succ (2^w - 2) = 2^w - 1 := by omega
      rw [← Nat.succ_mul, eqN]
    omega
  omega

private theorem ceil_positive {n w i : Nat} (hw : 0 < w) (hi : i < n) : i / w < ceilDiv n w := by
  apply (Nat.lt_div_iff_mul_lt hw).2
  have := Nat.div_mul_le_self i w
  omega

private theorem mod_inj {a b cap : Nat} (ha : a ≤ cap) (hb : b ≤ cap)
    (e : a % cap = b % cap) (zeros : a = 0 ↔ b = 0) : a = b := by
  by_cases h : a = cap
  · rw [h, Nat.mod_self] at e
    by_cases h' : b = cap
    · omega
    · rw [Nat.mod_eq_of_lt (by omega : b < cap)] at e; omega
  · rw [Nat.mod_eq_of_lt (by omega : a < cap)] at e
    by_cases h' : b = cap
    · rw [h', Nat.mod_self] at e; omega
    · rw [Nat.mod_eq_of_lt (by omega : b < cap)] at e; omega

private theorem packed_length {w : Nat} (hw : 2 ≤ w) {x y : List Bool}
    (hx : x.length ≤ 2^w) (hy : y.length ≤ 2^w)
    (e : SameView w (InputFormat.words w x .packed) (InputFormat.words w y .packed)) :
    x.length = y.length := by
  have L := congrArg BitVec.toNat e.length
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (packed_arrays_fit hw x hx),
    Nat.mod_eq_of_lt (packed_arrays_fit hw y hy)] at L
  have H := congrArg BitVec.toNat (e.read 0)
  simp [InputFormat.words, List.getD_eq_getElem?_getD] at H
  apply mod_inj hx hy H
  simp only [InputFormat.words, List.length_cons, List.length_map, List.length_range] at L
  have z : ceilDiv 0 w = 0 := Nat.div_eq_of_lt (by omega : 0 + w - 1 < w)
  constructor
  · intro a
    rw [a, z] at L
    by_cases b : 0 < y.length
    · have k := ceil_positive (by omega : 0 < w) b
      rw [Nat.zero_div] at k
      omega
    · omega
  · intro a
    rw [a, z] at L
    by_cases b : 0 < x.length
    · have k := ceil_positive (by omega : 0 < w) b
      rw [Nat.zero_div] at k
      omega
    · omega

private theorem packed_read {w : Nat} {x : List Bool} (hw : 2 ≤ w) {i : Nat}
    (hi : i < x.length) (hx : x.length ≤ 2^w) :
    (BitVec.ofNat w ((InputFormat.words w x .packed).getD
      (BitVec.ofNat w (i/w+1)).toNat 0)).getLsbD (i%w) = x[i] := by
  have fit := packed_arrays_fit hw x hx
  simp only [InputFormat.words, List.length_cons, List.length_map, List.length_range] at fit
  have j := ceil_positive (by omega : 0 < w) hi
  have k := Nat.mod_lt i (by omega : 0 < w)
  have digit : i%w < (List.ofFn (fun j : Fin w => x[i/w*w+j.val]?.getD false)).length := by
    rw [List.length_ofFn]; exact k
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i/w+1 < 2^w)]
  simp only [InputFormat.words, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_map, List.getElem?_range j, Option.map_some, Option.getD_some]
  rw [Nat.ofBits, BitVec.ofNat_toNat, BitVec.getLsbD_setWidth, decide_eq_true k,
    Bool.true_and, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem digit, Option.getD_some, List.getElem_ofFn]
  simp only [Nat.mul_comm (i/w) w, Nat.div_add_mod,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem packed_injective {w : Nat} (hw : 2 ≤ w) {x y : List Bool}
    (hx : x.length ≤ 2^w) (hy : y.length ≤ 2^w)
    (e : SameView w (InputFormat.words w x .packed) (InputFormat.words w y .packed)) : x = y := by
  apply List.ext_getElem (packed_length hw hx hy e)
  intro i ix iy
  rw [← packed_read hw ix hx, ← packed_read hw iy hy, e.read]

#print axioms packed_injective

private theorem bitwise_get {x : List Bool} {i : Nat} :
    (InputFormat.words 1 x .bitwise).getD i 0 = (x.getD i false).toNat := by
  simp only [InputFormat.words, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[i]? <;> rfl

private theorem zeros {w : Nat} {x : List Bool} (len : x.length = 2^w)
    (e : ∀ i < 2^w, x.getD i false = false) : x = List.replicate (2^w) false := by
  apply List.ext_getElem (by rw [len, List.length_replicate])
  intro i ix _
  have ex := e i (by omega)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ix, Option.getD_some,
    List.getElem_replicate] using ex

/-- The only unequal bitwise pair at a common positive width is the
    empty input versus the full array of zeros, in either order. -/
theorem bitwise_classification {w : Nat} (hw : 1 ≤ w) {x y : List Bool}
    (hx : x.length ≤ 2^w) (hy : y.length ≤ 2^w)
    (e : SameView w (InputFormat.words w x .bitwise) (InputFormat.words w y .bitwise)) :
    x = y ∨ (x = [] ∧ y = List.replicate (2^w) false) ∨
      (y = [] ∧ x = List.replicate (2^w) false) := by
  have L := congrArg BitVec.toNat e.length
  simp only [BitVec.toNat_ofNat, InputFormat.words, List.length_map] at L
  have inputs (i : Nat) (hi : i < 2^w) : x.getD i false = y.getD i false := by
    have a := congrArg BitVec.toNat (e.read (BitVec.ofNat w i))
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at a
    change (InputFormat.words 1 x .bitwise).getD i 0 % 2^w =
      (InputFormat.words 1 y .bitwise).getD i 0 % 2^w at a
    rw [bitwise_get, bitwise_get] at a
    have lt : 1 < 2^w := Nat.one_lt_two_pow (by omega)
    generalize x.getD i false = bx at a ⊢
    generalize y.getD i false = byy at a ⊢
    cases bx <;> cases byy <;> simp [Nat.mod_eq_of_lt lt] at a ⊢
  by_cases z : x.length = 0 ↔ y.length = 0
  · left
    apply List.ext_getElem (mod_inj hx hy L z)
    intro i ix iy
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ix,
      List.getElem?_eq_getElem iy, Option.getD_some] using inputs i (by omega)
  · by_cases xl : x.length = 0
    · right; left
      obtain rfl : x = [] := List.eq_nil_of_length_eq_zero xl
      refine ⟨rfl, zeros ?_ (fun i hi => (inputs i hi).symm)⟩
      by_cases hl : y.length = 2^w
      · exact hl
      · rw [Nat.mod_eq_of_lt (by omega : y.length < 2^w), xl, Nat.zero_mod] at L; omega
    · right; right
      have yl : y.length = 0 := by omega
      obtain rfl : y = [] := List.eq_nil_of_length_eq_zero yl
      refine ⟨rfl, zeros ?_ inputs⟩
      by_cases hl : x.length = 2^w
      · exact hl
      · rw [Nat.mod_eq_of_lt (by omega : x.length < 2^w), yl, Nat.zero_mod] at L; omega

#print axioms bitwise_classification
end WidthSeparation

namespace WidthSeparation
open Complexity WordRAM RamSpace

def paddedProgram (m : Nat) (f : InputFormat) : Program :=
  [match f with | .bitwise => .length 0 | .packed => .input 0 5,
   .const 1 (2^m), .op .xor 2 0 1, .const 3 1, .op .less 4 2 3, .print 4]

/-- One extra bit suffices for this witness in each format. -/
theorem one_more_bit (m : Nat) (hm : 0 < m) (f : InputFormat) :
    ProgramDecides (paddedProgram m f) f (fun n => width m n + 1) (chosenLength m) (fun _ => 6) := by
  classical
  have room (n : Nat) : n < 2 ^ (width m n + 1) :=
    Nat.lt_of_le_of_lt (admissible m hm n).2.1 (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  refine ⟨fun n => ⟨Nat.succ_pos _, Nat.le_of_lt (room n)⟩, fun x => ?_⟩
  let w := width m x.length + 1
  have pos : 0 < w := Nat.succ_pos _
  have mlt : m < w := by
    unfold w width
    split
    · omega
    · have nn : x.length ≠ 0 := by have := Nat.two_pow_pos m; omega
      have := (Nat.le_log2 nn (k := m)).2 (by omega)
      omega
  have equal : (BitVec.ofNat w x.length ^^^ BitVec.ofNat w (2^m) < BitVec.ofNat w 1) ↔ x ∈ chosenLength m := by
    rw [BitVec.lt_one_iff pos, BitVec.xor_eq_zero_iff, BitVec.toNat_eq,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (room x.length),
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) mlt)]
    rfl
  constructor
  · cases f <;> exact Nat.le_refl _
  · have out : ((if (BitVec.ofNat w x.length ^^^ BitVec.ofNat w (2^m)) < BitVec.ofNat w 1
        then (1 : BitVec w) else 0).toNat) = (decide (x ∈ chosenLength m)).toNat := by
      by_cases h : x ∈ chosenLength m
      · rw [ite_eq_left (equal.2 h), decide_eq_true h]
        exact BitVec.toNat_one pos
      · rw [ite_eq_right (fun bad => h (equal.1 bad)), decide_eq_false h]
        rfl
    cases f
    · change [(if (BitVec.ofNat w (x.map Bool.toNat).length ^^^ BitVec.ofNat w (2^m)) < BitVec.ofNat w 1
        then (1 : BitVec w) else 0).toNat] = _
      rw [List.length_map, out]
    · exact congrArg (fun a => [a]) out

#print axioms one_more_bit
end WidthSeparation
