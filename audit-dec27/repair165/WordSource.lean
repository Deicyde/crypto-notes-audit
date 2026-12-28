import Shared.Complexity.Definitions.WordRAM
import RamLinearTime.Definitions.InMemory
namespace Complexity.WordRAM
/-- The largest of the length of `x` and its entries. -/
def scale (x : List ℕ) : ℕ := x.foldr max x.length

/-- One machine serves all inputs. -/
structure Machine where
  program : Program
  factor : ℕ

namespace Machine

/-- A word has `factor + 1` times as many bits as the number `scale x`. -/
def wordLength (M : Machine) (x : List ℕ) : ℕ := (M.factor + 1) * ((scale x).log2 + 1)

/-- The deterministic run on `x`, in which every draw gives 0, halts within `t` steps with the output `y`. -/
def Outputs (M : Machine) (x y : List ℕ) (t : ℕ) : Prop := M.program.Outputs (M.wordLength x) x [] y t
end Machine
end Complexity.WordRAM
