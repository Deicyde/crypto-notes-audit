import Isa.A64.DiffTest

/- A closed computation using the unmodified AArch64 parser from note 15.
   The third command-line argument "any" selects A64.anyVl. -/
open Isa

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def loadRejected : Bool :=
  match A64.parseRaw "ldr x1, [x2, #0xfffffff8]".toList A64.anyVl with
  | .error e => e == "offset too large"
  | .ok _ => false

-- Execute the whole parser. This is a regression test, not a proof.
#guard loadRejected
#eval loadRejected

-- Separately prove the exact failure of the parser's offset check in Lean's kernel.
theorem offset_rejected : A64.offset 0xfffffff8 = .error "offset too large" := by rfl
#print axioms offset_rejected

-- Arithmetic from the published rows, given the documented trial count.
theorem rows_saturated : 24 * 96 = 2304 ∧ 32 * 96 = 3072 ∧ 96 + 96 = 192 := by decide
