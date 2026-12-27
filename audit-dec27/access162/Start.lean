import WidthSeparation

/-!
# Positive control for the introductory word RAM of note 162

In the extracted AnyOperations model, a memory cell stores b input bits
and each of the two length registers stores w bits. Both standard layouts
use the same decoder, including when the length is exactly 2^w.
The decoder is a mathematical inverse, without a time or space claim.
-/

namespace Audit162.Start
open RamSpace.AnyOperations

def inputLength {w : Nat} (c : Config w) : Nat :=
  (c.reg 0).toNat + 2^w * (c.reg 1).toNat

def readBit {w : Nat} (b : Nat) (c : Config w) (i : Nat) : Bool :=
  (c.mem (.ofNat w (i / b))).getLsbD (i % b)

def decode {w : Nat} (b : Nat) (c : Config w) : List Bool :=
  List.ofFn fun i : Fin (inputLength c) => readBit b c i.val

/-- The quotient is at most one, even when the low register wraps. -/
theorem length_start {w : Nat} (b : Nat) (hw : 1 ≤ w)
    {x : List Bool} (hx : x.length ≤ 2^w) :
    inputLength (Config.start w b x) = x.length := by
  have two : 2 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have high : x.length / 2^w < 2^w := by
    by_cases full : x.length = 2^w
    · rw [full, Nat.div_self (by omega : 0 < 2^w)]
      omega
    · rw [Nat.div_eq_of_lt (by omega : x.length < 2^w)]
      omega
  change (BitVec.ofNat w x.length).toNat +
    2^w * (BitVec.ofNat w (x.length / 2^w)).toNat = x.length
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt high, Nat.mod_add_div]

/-- Reading an input never needs an address beyond the last w-bit word. -/
theorem read_start {w b : Nat} (hb : 1 ≤ b) (fits : b ≤ w)
    {x : List Bool} (hx : x.length ≤ 2^w) {i : Nat} (hi : i < x.length) :
    readBit b (Config.start w b x) i = x[i] := by
  have addr : i / b < 2^w := Nat.lt_of_le_of_lt (Nat.div_le_self i b) (Nat.lt_of_lt_of_le hi hx)
  have off : i % b < b := Nat.mod_lt i hb
  have bit : i % b < w := Nat.lt_of_lt_of_le off fits
  have digit : i % b < (List.ofFn (fun j : Fin b => x[i/b*b+j.val]?.getD false)).length := by
    rw [List.length_ofFn]
    exact off
  simp only [readBit, Config.start, BitVec.toNat_ofNat, Nat.mod_eq_of_lt addr,
    List.getD_eq_getElem?_getD]
  rw [Nat.ofBits, BitVec.ofNat_toNat, BitVec.getLsbD_setWidth, decide_eq_true bit,
    Bool.true_and, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem digit, Option.getD_some,
    List.getElem_ofFn]
  simp only [Nat.mul_comm (i/b) b, Nat.div_add_mod, List.getElem?_eq_getElem hi,
    Option.getD_some]

theorem roundtrip {w b : Nat} (hb : 1 ≤ b) (fits : b ≤ w)
    {x : List Bool} (hx : x.length ≤ 2^w) :
    decode b (Config.start w b x) = x := by
  unfold decode
  apply List.ext_getElem
  · rw [List.length_ofFn, length_start b (Nat.le_trans hb fits) hx]
  · intro i _ hi
    rw [List.getElem_ofFn]
    exact read_start hb fits hx hi

theorem start_injective {w b : Nat} (hb : 1 ≤ b) (fits : b ≤ w)
    {x y : List Bool} (hx : x.length ≤ 2^w) (hy : y.length ≤ 2^w)
    (eq : Config.start w b x = Config.start w b y) : x = y :=
  (roundtrip hb fits hx).symm.trans ((congrArg (decode b) eq).trans (roundtrip hb fits hy))

/-- The exact initial configuration used by every introductory computer,
with arbitrary allowed width schedule and either layout. -/
theorem run_zero (C : Computer) (x : List Bool) :
    decode (if C.packed then C.w x.length else 1) (C.run x 0) = x := by
  have hw := C.one_le x.length
  have hx := C.le_two_pow x.length
  rw [Computer.run]
  split
  · exact roundtrip hw (Nat.le_refl _) hx
  · exact roundtrip (by decide) hw hx

/-- The two library collision pairs are both distinguished at one bit here. -/
theorem one_bit_controls :
    Config.start 1 1 [] ≠ Config.start 1 1 [false,false] ∧
    Config.start 1 1 [false,false] ≠ Config.start 1 1 [false,true] := by
  constructor <;> intro eq
  · have := start_injective (w := 1) (b := 1) (by decide) (by decide)
      (x := []) (y := [false,false]) (by decide) (by decide) eq
    cases this
  · have := start_injective (w := 1) (b := 1) (by decide) (by decide)
      (x := [false,false]) (y := [false,true]) (by decide) (by decide) eq
    cases this

#print axioms length_start
#print axioms read_start
#print axioms roundtrip
#print axioms start_injective
#print axioms run_zero
#print axioms one_bit_controls

end Audit162.Start
