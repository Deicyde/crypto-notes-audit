import Std

/- A six-bit vector is the natural number below 64 with the given binary digits.
   The first component lists the row vectors of one space. A set bit y in the
   second component puts column y in its rectangle. -/
namespace Flags146

abbrev Box := List Nat × Nat

def boxes : List Box :=
  [([0, 1, 4, 5, 16, 17, 20, 21], 0x0000050500000505),
   ([0, 1, 4, 5, 24, 25, 28, 29], 0x0500000505000005),
   ([0, 1, 8, 9, 48, 49, 56, 57], 0x0055000000000055),
   ([0, 1, 8, 9, 52, 53, 60, 61], 0x0005005000500005),
   ([0, 1, 12, 13, 32, 33, 44, 45], 0x0000000050055005),
   ([0, 1, 12, 13, 36, 37, 40, 41], 0x5000500000050005),
   ([0, 1, 16, 17, 36, 37, 52, 53], 0x0000505000000505),
   ([0, 1, 20, 21, 44, 45, 56, 57], 0x0050050050000005),
   ([0, 1, 24, 25, 40, 41, 48, 49], 0x5500000000000055),
   ([0, 1, 28, 29, 32, 33, 60, 61], 0x0000000005505005),
   ([0, 2, 4, 6, 8, 10, 12, 14], 0x0003000300030003),
   ([0, 2, 16, 18, 32, 34, 48, 50], 0x0000000000003333),
   ([0, 2, 20, 22, 40, 42, 60, 62], 0x3000030000300003),
   ([0, 2, 24, 26, 44, 46, 52, 54], 0x0300003030000003),
   ([0, 2, 28, 30, 36, 38, 56, 58], 0x0030300003000003),
   ([0, 3, 4, 7, 8, 11, 12, 15], 0x0009000900090009),
   ([0, 3, 16, 19, 32, 35, 48, 51], 0x0000000000009999),
   ([0, 3, 20, 23, 40, 43, 60, 63], 0x9000090000900009),
   ([0, 3, 24, 27, 44, 47, 52, 55], 0x0900009090000009),
   ([0, 3, 28, 31, 36, 39, 56, 59], 0x0090900009000009),
   ([0, 4, 9, 13, 18, 22, 27, 31], 0x0804020108040201),
   ([0, 4, 9, 13, 19, 23, 26, 30], 0x0204080102040801),
   ([0, 5, 8, 13, 50, 55, 58, 63], 0x0021008400840021),
   ([0, 5, 8, 13, 51, 54, 59, 62], 0x0081002400240081),
   ([0, 5, 9, 12, 34, 39, 43, 46], 0x8004800420012001),
   ([0, 5, 9, 12, 35, 38, 42, 47], 0x2004200480018001),
   ([0, 6, 16, 22, 33, 39, 49, 55], 0x0000828200004141),
   ([0, 6, 18, 20, 41, 47, 59, 61], 0x4080010280400201),
   ([0, 6, 24, 30, 43, 45, 51, 53], 0x8100004242000081),
   ([0, 6, 26, 28, 35, 37, 57, 63], 0x0240400201808001),
   ([0, 7, 16, 23, 33, 38, 49, 54], 0x0000282800004141),
   ([0, 7, 19, 20, 41, 46, 58, 61], 0x4020010820400801),
   ([0, 7, 24, 31, 42, 45, 50, 53], 0x2100004848000021),
   ([0, 7, 27, 28, 34, 37, 57, 62], 0x0840400801202001),
   ([0, 10, 17, 27, 33, 43, 48, 58], 0x8822000000004411),
   ([0, 10, 19, 25, 39, 45, 52, 62], 0x0402801040200801),
   ([0, 10, 21, 31, 35, 41, 54, 60], 0x4002042008108001),
   ([0, 10, 23, 29, 37, 47, 50, 56], 0x0012480084000021),
   ([0, 11, 17, 26, 33, 42, 48, 59], 0x2288000000004411),
   ([0, 11, 18, 25, 38, 45, 52, 63], 0x0408201040800201),
   ([0, 11, 21, 30, 34, 41, 55, 60], 0x4008048002102001),
   ([0, 11, 22, 29, 37, 46, 51, 56], 0x0018420024000081),
   ([0, 14, 17, 31, 32, 46, 49, 63], 0x0000000028821441),
   ([0, 14, 19, 29, 36, 42, 55, 57], 0x2040108004020801),
   ([0, 14, 21, 27, 38, 40, 51, 61], 0x1800240000420081),
   ([0, 14, 23, 25, 34, 44, 53, 59], 0x0480084010022001),
   ([0, 15, 17, 30, 32, 47, 49, 62], 0x0000000082281441),
   ([0, 15, 18, 29, 36, 43, 54, 57], 0x8040102004080201),
   ([0, 15, 21, 26, 39, 40, 50, 61], 0x1200840000480021),
   ([0, 15, 22, 25, 35, 44, 53, 58], 0x0420024010088001)]
-- end boxes

/-- The ordinary binary inner product in the six displayed coordinates. -/
def dot (x y : Nat) : Bool :=
  (x.testBit 0 && y.testBit 0) ^^ (x.testBit 1 && y.testBit 1) ^^
  (x.testBit 2 && y.testBit 2) ^^ (x.testBit 3 && y.testBit 3) ^^
  (x.testBit 4 && y.testBit 4) ^^ (x.testBit 5 && y.testBit 5)

/-- The incidence bits in column position y of the six coordinate tests. -/
def stripe : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000

def term (x i : Nat) : Nat := if x.testBit i then stripe i else 0

def zeros (x : Nat) : Nat :=
  0xffffffffffffffff ^^^ (term x 0 ^^^ term x 1 ^^^ term x 2 ^^^
    term x 3 ^^^ term x 4 ^^^ term x 5)

theorem zeros_bit (x y : Nat) (hy : y < 64) : (zeros x).testBit y = !dot x y := by
  have flat : (List.range 64).all (fun j => Nat.testBit 0xffffffffffffffff j) = true :=
    by decide +kernel
  have tab : (List.range 6).all (fun i => (List.range 64).all (fun j =>
      (stripe i).testBit j == j.testBit i)) = true := by decide +kernel
  have ones := List.all_eq_true.mp flat y (List.mem_range.mpr hy)
  have bit (i : Nat) (hi : i < 6) : (term x i).testBit y = (x.testBit i && y.testBit i) := by
    have line := List.all_eq_true.mp tab i (List.mem_range.mpr hi)
    have h := List.all_eq_true.mp line y (List.mem_range.mpr hy)
    have eq : (stripe i).testBit y = y.testBit i := beq_iff_eq.mp h
    unfold term
    cases x.testBit i <;> simp [eq]
  simp only [zeros,Nat.testBit_xor,ones,bit 0 (by decide),bit 1 (by decide),bit 2 (by decide),
    bit 3 (by decide),bit 4 (by decide),bit 5 (by decide),Bool.true_xor,dot]

/-- For one x, union the column masks of all boxes whose row set contains x. -/
def covered (x : Nat) : List Box → Nat
  | [] => 0
  | b :: bs => (if b.1.contains x then b.2 else 0) ||| covered x bs

theorem covered_bit (x y : Nat) (bs : List Box) : (covered x bs).testBit y = true ↔
    ∃ b ∈ bs, x ∈ b.1 ∧ b.2.testBit y = true := by
  induction bs with
  | nil => simp [covered]
  | cons b bs ih =>
    by_cases h : x ∈ b.1 <;> simp [covered,Nat.testBit_or,h,ih]

set_option maxHeartbeats 2000000 in
theorem check_rows : (List.range 64).all (fun x => covered x boxes == zeros x) = true := by
  decide +kernel

theorem exact_cover (x y : Nat) (hx : x < 64) (hy : y < 64) :
    (∃ b ∈ boxes, x ∈ b.1 ∧ b.2.testBit y = true) ↔ dot x y = false := by
  have e : covered x boxes = zeros x :=
    beq_iff_eq.mp (List.all_eq_true.mp check_rows x (List.mem_range.mpr hx))
  rw [← covered_bit,e,zeros_bit _ _ hy]
  simp

/-- The usual subspace test over the binary field. The eight distinct
    elements include zero and are closed under vector addition (xor). -/
def plane (s : List Nat) : Bool :=
  s.length == 8 && decide s.Nodup && s.contains 0 &&
  s.all (fun x => x < 64 && s.all (fun y => s.contains (x ^^^ y)))

set_option maxHeartbeats 2000000 in
theorem shape : boxes.length = 50 ∧ boxes.all (fun b => plane b.1) = true := by
  decide +kernel

theorem subspaces (b : Box) (hb : b ∈ boxes) :
    b.1.length = 8 ∧ b.1.Nodup ∧ 0 ∈ b.1 ∧
    (∀ x ∈ b.1, x < 64) ∧ ∀ x ∈ b.1, ∀ z ∈ b.1, x ^^^ z ∈ b.1 := by
  have h : plane b.1 = true := List.all_eq_true.mp shape.2 b hb
  simp only [plane,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem,
    List.all_eq_true] at h
  obtain ⟨⟨⟨len,distinct⟩,zero⟩,closed⟩ := h
  exact ⟨len,distinct,zero,fun x hx => (closed x hx).1,fun x hx => (closed x hx).2⟩

theorem flags (x y : Nat) (hx : x < 64) (hy : y < 64) (inc : dot x y = false) :
    ∃ b ∈ boxes, plane b.1 = true ∧ x ∈ b.1 ∧ ∀ z ∈ b.1, dot z y = false := by
  obtain ⟨b,hb,mem,hit⟩ := (exact_cover x y hx hy).mpr inc
  have h := List.all_eq_true.mp shape.2 b hb
  refine ⟨b,hb,h,mem,?_⟩
  intro z hz
  have hz' := (subspaces b hb).2.2.2.1 z hz
  exact (exact_cover z y hz' hy).mp ⟨b,hb,hz,hit⟩

#print axioms zeros_bit
#print axioms covered_bit
#print axioms check_rows
#print axioms exact_cover
#print axioms shape
#print axioms subspaces
#print axioms flags

end Flags146
