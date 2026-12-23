import FitsMemory
import FirstCell

namespace RamLinearTime.FirstCell

open InMemory

theorem repaired_iff : InMemorySpeedupWithRoom ↔
    ∀ (M : Machine) (d : ℕ), (∀ r, .guess r ∉ M.program) → ∃ (V : Machine) (C K : ℕ), Fitted M V d C K := by
  constructor
  · intro h M d hm
    obtain ⟨V, C, K, hc, hk, clean, allInputs⟩ := h M d hm
    refine ⟨V, C, K, hc, hk, clean, ?_⟩
    intro x t lo hi
    obtain ⟨room, body⟩ := allInputs x t lo hi
    exact ⟨⟨room.1, room.2.1⟩, body⟩
  · intro h M d hm
    obtain ⟨V, C, K, hc, hk, clean, allInputs⟩ := h M d hm
    refine ⟨V, C, K, hc, hk, clean, ?_⟩
    intro x t lo hi
    obtain ⟨⟨enough, timeFits⟩, body⟩ := allInputs x t lo hi
    exact ⟨⟨enough, timeFits, memory_reads V.program enough timeFits⟩, body⟩

#print axioms repaired_iff

end RamLinearTime.FirstCell
