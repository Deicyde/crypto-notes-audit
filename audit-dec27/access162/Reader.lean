import WidthSeparation

/-!
Read the introductory machine's initial length registers and any one cell
using the textbook machine. The singleton stream supplies the address,
independently of the input and of the width. No advice or coins are needed.
-/

namespace Audit162
open Complexity WordRAM RamSpace

def Legal (W : Nat → Nat) := ∀ n, 1 ≤ W n ∧ n ≤ 2 ^ W n

/-- The exact two exceptions. -/
def Good (W : Nat → Nat) : InputFormat → Prop
  | .bitwise => W (2 ^ W 0) ≠ W 0
  | .packed => W 2 ≠ 1

def blockSize (w : Nat) : InputFormat → Nat
  | .bitwise => 1
  | .packed => w

def answer (w : Nat) (f : InputFormat) (x : List Bool) (a : Nat) : List Nat :=
  let s := AnyOperations.Config.start w (blockSize w f) x
  [(s.reg 0).toNat, (s.reg 1).toNat, (s.mem (.ofNat w a)).toNat]

def Reads (p : Program) (W : Nat → Nat) (f : InputFormat) (t : List Bool → Nat → Nat) : Prop :=
  ∀ (x : List Bool) (a : Nat), p.Outputs (W x.length) (f.words (W x.length) x)
    [a] (answer (W x.length) f x a) (t x a)

def ltBit {w : Nat} (u v : BitVec w) : BitVec w := if u < v then 1 else 0

/-- Register 8 starts at zero. Register 0 holds the low length.
Register 3 distinguishes the empty input's width. Register 6 holds
the high length. Register 7 holds the requested data word. -/
def bits (m : Nat) : Program :=
  [.length 0, .const 1 (2 ^ m), .const 2 (2 ^ (m-1)), .op .less 3 1 2,
   .const 4 1, .op .less 5 0 4, .op .less 6 3 5, .draw 9, .input 7 9,
   .print 0, .print 6, .print 7]

/-- Register 3 tests for a one-word array. Shift the address by one to
skip the header. A wrapped address is outside the data and must give 0. -/
def packs : Program :=
  [.input 0 8, .length 1, .const 4 1, .op .xor 2 1 4, .op .less 3 2 4,
   .op .less 5 0 4, .op .less 6 3 5, .draw 9, .op .add 10 9 4,
   .input 11 10, .op .less 12 8 10, .op .mul 7 11 12,
   .print 0, .print 6, .print 7]

theorem bits_eval (m w a : Nat) (z : List Nat) :
    (bits m).Outputs w z [a]
      [(BitVec.ofNat w z.length).toNat,
       (ltBit (ltBit (BitVec.ofNat w (2^m)) (.ofNat w (2^(m-1))))
         (ltBit (.ofNat w z.length) 1)).toNat,
       (BitVec.ofNat w (z.getD (BitVec.ofNat w a).toNat 0)).toNat] 12 :=
  by
    simp [Program.Outputs, bits, Program.run, Instr.exec, Config.assign, Op.eval, ltBit]

def shifted {w : Nat} (z : List Nat) (u : BitVec w) : BitVec w :=
  BitVec.ofNat w (z.getD (u + 1).toNat 0) * ltBit 0 (u + 1)

theorem packs_eval (w a n : Nat) (z : List Nat) :
    packs.Outputs w (n :: z) [a]
      [(BitVec.ofNat w n).toNat,
       (ltBit (ltBit ((BitVec.ofNat w (n :: z).length) ^^^ 1) 1)
         (ltBit (.ofNat w n) 1)).toNat,
       (shifted (n :: z) (BitVec.ofNat w a)).toNat] 15 :=
  by
    simp [Program.Outputs, packs, Program.run, Instr.exec, Config.assign, Op.eval, ltBit, shifted]

#print axioms bits_eval
#print axioms packs_eval

/-- The two tests only have to disagree in two cases, zero and capacity. -/
private theorem high {w n : Nat} (pos : 0 < w) (fits : n ≤ 2^w)
    (test : BitVec w) (hz : n = 0 → test = 1) (ht : n = 2^w → test = 0) :
    ltBit test (ltBit (.ofNat w n) 1) = BitVec.ofNat w (n / 2^w) := by
  have cap := Nat.two_pow_pos w
  have l : (0 : BitVec w) < 1 := (BitVec.lt_one_iff pos).2 rfl
  by_cases full : n = 2^w
  · have e : BitVec.ofNat w n = 0 := by
      erw [BitVec.toNat_eq, BitVec.toNat_ofNat, full, Nat.mod_self, BitVec.toNat_zero]
    rw [ht full, e, full, Nat.div_self cap]
    simp only [ltBit, ite_eq_left l]
    rfl
  · have nn : n < 2^w := by omega
    rw [Nat.div_eq_of_lt nn]
    by_cases zero : n = 0
    · rw [hz zero, zero]
      change ltBit 1 (ltBit (0 : BitVec w) 1) = 0
      simp only [ltBit, ite_eq_left l, ite_eq_right (BitVec.lt_irrefl _)]
    · have nz : ¬ BitVec.ofNat w n < 1 := by
        erw [BitVec.lt_one_iff pos, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nn,
          BitVec.toNat_zero]
        exact zero
      have no : ¬test < 0 := by exact fun e => Nat.not_lt_zero _ (BitVec.lt_def.mp e)
      simp only [ltBit, ite_eq_right nz, ite_eq_right no]
      rfl

private theorem width_test {w m : Nat} (hm : 0 < m) :
    ltBit (BitVec.ofNat w (2^m)) (.ofNat w (2^(m-1))) =
      if w = m then 1 else 0 := by
  unfold ltBit
  simp only [BitVec.lt_def, BitVec.toNat_ofNat]
  have lt : 2^(m-1) < 2^m := Nat.pow_lt_pow_right (by decide) (by omega)
  by_cases same : w = m
  · subst w
    simp only [Nat.mod_self, Nat.mod_eq_of_lt lt, ite_eq_left (Nat.two_pow_pos _), ite_true]
  by_cases larger : m < w
  · have big : 2^m < 2^w := Nat.pow_lt_pow_right (by decide) larger
    rw [Nat.mod_eq_of_lt big, Nat.mod_eq_of_lt (Nat.lt_trans lt big),
      ite_eq_right (by omega : ¬ 2^m < 2^(m-1)), ite_eq_right same]
  · rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : w ≤ m)),
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : w ≤ m-1)),
      ite_eq_right (by decide : ¬ (0:Nat) < 0), ite_eq_right same]

theorem bits_high {W : Nat → Nat} (ok : Legal W) (safe : Good W .bitwise) (n : Nat) :
    let w := W n
    ltBit (ltBit (BitVec.ofNat w (2^(W 0))) (.ofNat w (2^(W 0-1))))
      (ltBit (.ofNat w n) 1) = BitVec.ofNat w (n / 2^w) := by
  dsimp only
  apply high (ok n).1 (ok n).2
  · intro e
    rw [width_test (ok 0).1, e, ite_eq_left rfl]
  · intro e
    have mismatch : W n ≠ W 0 := by
      intro same
      have atCap : n = 2^(W 0) := e.trans (congrArg (2^·) same)
      exact safe ((congrArg W atCap).symm.trans same)
    rw [width_test (ok 0).1, ite_eq_right mismatch]

theorem packs_high_at {w : Nat} (x : List Bool) (pos : 0 < w)
    (fits : x.length ≤ 2^w) (safe : x.length = 2^w → 2 ≤ w) :
    ltBit (ltBit ((BitVec.ofNat w (InputFormat.words w x .packed).length) ^^^ 1) 1)
      (ltBit (.ofNat w x.length) 1) = BitVec.ofNat w (x.length / 2^w) := by
  apply high pos fits
  · intro e
    have z : ceilDiv 0 w = 0 := Nat.div_eq_of_lt (by omega : 0+w-1 < w)
    have eq : (InputFormat.words w x .packed).length = 1 := by
      simp only [InputFormat.words, List.length_cons, List.length_map, List.length_range, e, z]
    rw [eq]
    exact ite_eq_left ((BitVec.lt_one_iff pos).2 (BitVec.xor_eq_zero_iff.mpr rfl))
  · intro e
    have wide := safe e
    have size := WidthSeparation.packed_arrays_fit wide x fits
    have many : 0 < ceilDiv x.length w := by
      apply (Nat.lt_div_iff_mul_lt pos).2
      have ax : 0 < x.length := Nat.lt_of_lt_of_eq (Nat.two_pow_pos _) e.symm
      omega
    apply ite_eq_right
    erw [BitVec.lt_one_iff pos, BitVec.xor_eq_zero_iff, BitVec.toNat_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt size, BitVec.toNat_one pos]
    change (InputFormat.words w x .packed).length ≠ 1
    simp only [InputFormat.words, List.length_cons, List.length_map, List.length_range]
    omega

theorem packs_high {W : Nat → Nat} (ok : Legal W) (safe : Good W .packed) (x : List Bool) :
    let w := W x.length
    ltBit (ltBit ((BitVec.ofNat w (InputFormat.words w x .packed).length) ^^^ 1) 1)
      (ltBit (.ofNat w x.length) 1) = BitVec.ofNat w (x.length / 2^w) := by
  dsimp only
  let w := W x.length
  have pos : 0 < w := (ok _).1
  apply packs_high_at x pos (ok _).2
  intro e
  apply Nat.le_of_not_lt
  intro h
  have one : w = 1 := by omega
  have ex : x.length = 2 := e.trans (by rw [one, Nat.pow_one])
  exact safe ((congrArg W ex).symm.trans one)

#print axioms bits_high
#print axioms packs_high

private theorem bit_cell (w : Nat) (x : List Bool) (u : BitVec w) :
    BitVec.ofNat w ((x.map Bool.toNat).getD u.toNat 0) =
    (AnyOperations.Config.start w 1 x).mem u := by
  change BitVec.ofNat w _ = BitVec.ofNat w
    (Nat.ofBits fun j : Fin 1 => x.getD (u.toNat * 1 + j.val) false)
  have e : (x.map Bool.toNat).getD u.toNat 0 = (x.getD u.toNat false).toNat := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases x[u.toNat]? <;> rfl
  rw [e]
  have one (b : Bool) : b.toNat = Nat.ofBits (fun _ : Fin 1 => b) := by cases b <;> rfl
  rw [one]
  congr 2
  funext j
  have hj : j.val = 0 := by omega
  rw [hj, Nat.mul_one, Nat.add_zero]

/-- Reading the successor address, masked on overflow, is precisely
reading one word of the tail with zero padding. -/
theorem shift_tail {w : Nat} (pos : 0 < w) (n : Nat) (z : List Nat)
    (short : z.length < 2^w) (u : BitVec w) :
    shifted (n :: z) u = BitVec.ofNat w (z.getD u.toNat 0) := by
  have add : (u + 1).toNat = (u.toNat + 1) % 2^w := by
    erw [BitVec.toNat_add, BitVec.toNat_one pos]
  unfold shifted ltBit
  simp only [BitVec.lt_def, show (0 : BitVec w).toNat = 0 from rfl, add]
  by_cases room : u.toNat + 1 < 2^w
  · erw [Nat.mod_eq_of_lt room, ite_eq_left (Nat.succ_pos _), BitVec.mul_one]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  · have edge : u.toNat + 1 = 2^w := by have := u.isLt; omega
    erw [edge, Nat.mod_self, ite_eq_right (Nat.lt_irrefl _), BitVec.mul_zero,
      List.getD_eq_getElem?_getD (l := z), List.getElem?_eq_none (by omega : z.length ≤ u.toNat)]
    rfl

def payload (w : Nat) (x : List Bool) : List Nat :=
  (List.range (ceilDiv x.length w)).map fun i =>
    Nat.ofBits fun j : Fin w => x.getD (i*w+j.val) false

private theorem payload_short {W : Nat → Nat} (ok : Legal W) (safe : Good W .packed)
    (x : List Bool) : (payload (W x.length) x).length < 2^(W x.length) := by
  have pos := (ok x.length).1
  by_cases h : 2 ≤ W x.length
  · have := WidthSeparation.packed_arrays_fit h x (ok _).2
    change (payload (W x.length) x).length + 1 < 2^(W x.length) at this
    omega
  · have hw : W x.length = 1 := by omega
    have hlen := (ok x.length).2
    have ne : x.length ≠ 2 := fun e => safe ((congrArg W e).symm.trans hw)
    rw [hw] at hlen ⊢
    simp only [payload, List.length_map, List.length_range, ceilDiv, Nat.div_one]
    omega

private theorem pack_cell {w : Nat} (pos : 0 < w) (x : List Bool) (u : BitVec w) :
    BitVec.ofNat w ((payload w x).getD u.toNat 0) =
    (AnyOperations.Config.start w w x).mem u := by
  unfold payload
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases good : u.toNat < ceilDiv x.length w
  · rw [List.getElem?_range good]
    rfl
  have beyond : x.length ≤ u.toNat*w := by
    apply Nat.le_of_not_lt
    intro h
    apply good
    apply (Nat.lt_div_iff_mul_lt pos).2
    omega
  rw [List.getElem?_eq_none (by rw [List.length_range]; omega :
    (List.range (ceilDiv x.length w)).length ≤ u.toNat)]
  change (0 : BitVec w) = BitVec.ofNat w
    (Nat.ofBits fun j : Fin w => x.getD (u.toNat*w+j.val) false)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  erw [BitVec.getLsbD_zero, Nat.ofBits, BitVec.ofNat_toNat, BitVec.getLsbD_setWidth,
    decide_eq_true hi, Bool.true_and, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left hi, Option.getD_some, List.getElem?_eq_none (by omega : x.length ≤ u.toNat*w+i)]
  rfl

theorem read_bitwise {W : Nat → Nat} (ok : Legal W) (safe : Good W .bitwise) :
    Reads (bits (W 0)) W .bitwise (fun _ _ => 12) := by
  intro x a
  have r := bits_eval (W 0) (W x.length) a (x.map Bool.toNat)
  rw [List.length_map, bits_high ok safe, bit_cell] at r
  exact r

theorem read_packed {W : Nat → Nat} (ok : Legal W) (safe : Good W .packed) :
    Reads packs W .packed (fun _ _ => 15) := by
  intro x a
  let w := W x.length
  have h : 0 < w := (ok _).1
  have r := packs_eval w a x.length (payload w x)
  have e : x.length :: payload w x = InputFormat.words w x .packed := rfl
  rw [shift_tail h x.length _ (payload_short ok safe x), pack_cell h, e, packs_high ok safe x] at r
  exact r

#print axioms shift_tail
#print axioms read_bitwise
#print axioms read_packed

/-- The running time may depend on the entire input and on the query. -/
private theorem unique_output {w : Nat} {x y r b c : List Nat} {p : Program} {s t : Nat}
    (same : ∀ k, p.run w x r k = p.run w y r k)
    (hx : p.Outputs w x r b s) (hy : p.Outputs w y r c t) : b = c := by
  have e := same (s+t)
  rw [WidthSeparation.stopped hx.1, Nat.add_comm, WidthSeparation.stopped hy.1] at e
  exact hx.2.symm.trans ((congrArg Config.output e).trans hy.2)

theorem need_bitwise {W : Nat → Nat} (ok : Legal W) {p : Program} {t : List Bool → Nat → Nat}
    (r : Reads p W .bitwise t) : Good W .bitwise := by
  intro bad
  let m := W 0
  have h : 0 < m := (ok _).1
  have x := r [] 0
  have y := r (List.replicate (2^m) false) 0
  have bm : W (2^m) = m := bad
  simp only [List.length_nil, InputFormat.words, List.map_nil] at x
  simp only [List.length_replicate, bm, InputFormat.words, List.map_replicate, Bool.toNat_false] at y
  have e := unique_output (RamReview.bitwise_collision m p [0]) x y
  have second := congrArg (fun z : List Nat => z[1]?) e
  change some ((BitVec.ofNat m (0 / 2^m)).toNat) =
    some ((BitVec.ofNat m ((List.replicate (2^m) false).length / 2^m)).toNat) at second
  rw [List.length_replicate, Nat.div_self (Nat.two_pow_pos _), Nat.zero_div] at second
  change some 0 = some ((1 : BitVec m).toNat) at second
  erw [BitVec.toNat_one h] at second
  contradiction

theorem need_packed {W : Nat → Nat} {p : Program} {t : List Bool → Nat → Nat}
    (r : Reads p W .packed t) : Good W .packed := by
  intro bad
  have x := r [false,false] 1
  have y := r [false,true] 1
  have one : W 2 = 1 := bad
  simp only [List.length_cons, List.length_nil, one] at x y
  have e := unique_output (RamReview.packed_collision p [1]) x y
  change ([0,1,0] : List Nat) = [0,1,1] at e
  contradiction

def cost : InputFormat → Nat
  | .bitwise => 12
  | .packed => 15

/-- A successful reader with unrestricted deadlines implies one with a fixed cost. -/
theorem exact_criterion {W : Nat → Nat} (ok : Legal W) (f : InputFormat) :
    (∃ p t, Reads p W f t) ↔ Good W f := by
  cases f with
  | bitwise =>
    exact ⟨fun ⟨_, _, r⟩ => need_bitwise ok r,
      fun g => ⟨_, _, read_bitwise ok g⟩⟩
  | packed =>
    exact ⟨fun ⟨_, _, r⟩ => need_packed r,
      fun g => ⟨_, _, read_packed ok g⟩⟩

theorem bounded_iff {W : Nat → Nat} (ok : Legal W) (f : InputFormat) :
    (∃ p t, Reads p W f t) ↔ ∃ p, Reads p W f (fun _ _ => cost f) := by
  refine ⟨fun h => ?_, fun ⟨_, r⟩ => ⟨_, _, r⟩⟩
  have g := (exact_criterion ok f).mp h
  cases f with
  | bitwise => exact ⟨_, read_bitwise ok g⟩
  | packed => exact ⟨_, read_packed ok g⟩

#print axioms need_bitwise
#print axioms need_packed
#print axioms exact_criterion
#print axioms bounded_iff
end Audit162
