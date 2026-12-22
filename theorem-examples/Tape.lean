import Shared.Complexity.Definitions.WordRAM
/-!
A test of a hypothetical change to the RAM statement of note 164.
Giving a RAM an arbitrary one-way advice tape, without charging its
position or charging silent steps, lets a fixed machine evaluate any
truth table in one input read per bit. This is NOT the cost model of
the actual Lean theorem. No test here uses the product function.
-/
open Complexity.WordRAM
namespace Tape

-- Register 0 is the current depth. Register 1 stores n, register 2 stores
-- one. Registers 3 and 4 receive a (depth,label) record. Register 5 holds
-- scratch values. Register 6 stays zero for unconditional jumps.
def lookup : Program :=
  [.length 1,           -- 0
   .const 2 1,          -- 1
   .draw 3,             -- 2: root, or left child
   .draw 4,             -- 3
   .op .sub 5 1 0,      -- 4: stop at depth n
   .jumpIfZero 5 16,    -- 5
   .input 5 0,          -- 6: read bit at current depth
   .op .add 0 0 2,      -- 7: next depth
   .jumpIfZero 5 2,     -- 8: zero picks the left child
   .draw 3,             -- 9: one skips the left child's own record
   .draw 4,             -- 10
   .draw 3,             -- 11: seek the next record at the target depth
   .draw 4,             -- 12
   .op .sub 5 3 0,      -- 13
   .jumpIfZero 5 4,     -- 14: right child found
   .jumpIfZero 6 11,    -- 15
   .print 4]            -- 16

theorem noSpace (w : Nat) (x r : List Nat) : lookup.UsesSpace w x r 0 := by
  intro t i _
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Program.run]
    generalize lookup.run w x r t = c at *
    cases hg : lookup[c.pc]? with
    | none => exact ih
    | some a =>
      have ha := List.mem_of_getElem? hg
      simp [lookup] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ih

-- Encode the tree in preorder. Leaf v gets bit v of the truth table f,
-- with the first input bit taken as the most significant bit of v.
def tape (f d v : Nat) : Nat → List Nat
  | 0 => [d, (f >>> v) % 2]
  | k+1 => d :: 0 :: (tape f (d+1) (2*v) k ++ tape f (d+1) (2*v+1) k)

-- Take a separate instrumented trace using the very same Instr.exec.
-- Check that only the intended addresses are read and that no draw is
-- attempted on an empty tape. Return elapsed steps and read addresses.
def count {w : Nat} (x : List Nat) (c : Config w) (q : List Nat) (t : Nat) :
    Nat → Option (Nat × List Nat)
  | 0 => none
  | k+1 =>
    match lookup[c.pc]? with
    | none => some (t,q.reverse)
    | some a =>
      let c' := a.exec x c
      match a with
      | .draw _ => if c.stream.isEmpty then none else count x c' q (t+1) k
      | .input _ j => count x c' ((c.reg j).toNat :: q) (t+1) k
      | _ => count x c' q (t+1) k

def test (n : Nat) (fs : List Nat) : IO Unit := do
  let w := n.log2 + 1
  let mut lo := 2^(n+6)
  let mut hi := 0
  for f in fs do
    let r := tape f 0 0 n
    unless r.length == 2*(2^(n+1)-1) do throw <| IO.userError "bad encoding"
    for v in [:2^n] do
      let x := (List.range n).map fun j => (v >>> (n-1-j)) % 2
      let some (t,q) := count x (lookup.run w x r 0) [] 0 (6*r.length + 10*n + 10)
        | throw <| IO.userError "out of fuel or failed draw"
      -- Rerun with the repository's unmodified Program.run.
      let c := lookup.run w x r t
      unless q == List.range n && c.pc >= lookup.length &&
             c.output == [(f >>> v) % 2] do
        throw <| IO.userError s!"failed n={n} f={f} v={v}"
      lo := min lo t
      hi := max hi t
  IO.println s!"n={n}, w={w}, tables={fs.length}, runs={fs.length * 2^n}, reads={n}, steps={lo}..{hi}"

#print axioms noSpace
#eval test 1 (List.range 4)
#eval test 2 (List.range 16)
#eval test 3 (List.range 256)
#eval test 4 [0, 65535, 0x9696, 0x1875]
#eval test 5 [0, 0xffffffff, 0x69473bee]
end Tape
