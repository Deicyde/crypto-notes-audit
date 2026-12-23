import FitsLibrary
import ThirdCell

namespace RamLinearTime.ThirdCell

open Complexity.WordRAM

/-- The cost comparison uses exactly the quantified body of the library theorem. -/
theorem upstream_iff : Speedup ↔ ∀ (M : Machine) (d : ℕ), ∃ (V : Machine) (C K : ℕ), Witness M V d C K :=
  Iff.rfl

/-- The two numeric conditions imply the readback guarantees in the repaired form. -/
theorem repaired_iff : SpeedupWithRoom ↔
    ∀ (M : Machine) (d : ℕ), ∃ (V : Machine) (C K : ℕ), Fitted M V d C K := by
  constructor
  · intro h M d
    obtain ⟨V, C, K, hc, hk, allInputs⟩ := h M d
    refine ⟨V, C, K, hc, hk, ?_⟩
    intro x t lo hi
    obtain ⟨room, body⟩ := allInputs x t lo hi
    exact ⟨⟨room.1, room.2.1⟩, body⟩
  · intro h M d
    obtain ⟨V, C, K, hc, hk, allInputs⟩ := h M d
    refine ⟨V, C, K, hc, hk, ?_⟩
    intro x t lo hi
    obtain ⟨⟨enough, timeFits⟩, body⟩ := allInputs x t lo hi
    exact ⟨⟨enough, timeFits, library_reads enough timeFits⟩, body⟩

#print axioms upstream_iff
#print axioms repaired_iff

end RamLinearTime.ThirdCell
