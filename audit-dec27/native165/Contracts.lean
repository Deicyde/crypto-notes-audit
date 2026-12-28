
namespace Widen.Original
open RamLinearTime
open Complexity.WordRAM (Machine)
noncomputable section

def schedule : Schedule where
  star := logStar
  len := certificateLength
  bounds t h := ⟨logStar_pos h, logStar_le_log2 t⟩
  ceil _ _ h _ := certificateLength_le_iff h

def LibraryFit : Prop :=
  ∀ (M : Machine) (d : ℕ), ∃ V C K,
    libraryWitness schedule (fun x t => M.Outputs x.entries [1] t) d V C K True

def MemoryFit : Prop :=
  ∀ (M : InMemory.Machine) (d : ℕ), (∀ r, .guess r ∉ M.program) → ∃ V C K,
    memoryWitness schedule (fun x t => M.after x [] t = .accept) d V C K True

/-- These connect the widened contracts to the *original* proposition names.
    Neither equivalence calls either speedup theorem. -/
theorem library : Speedup ↔ LibraryFit := by
  unfold LibraryFit Speedup
  refine forall_congr' fun M => forall_congr' fun d => ?_
  refine Iff.trans ?_ (library_iff schedule (fun x t => M.Outputs x.entries [1] t) d)
  simp only [libraryWitness, Verified,
    false_implies, true_and, and_true, schedule, certificateLength]
  rfl

theorem memory : InMemorySpeedup ↔ MemoryFit := by
  unfold MemoryFit InMemorySpeedup
  refine forall_congr' fun M => forall_congr' fun d => forall_congr' fun _ => ?_
  refine Iff.trans ?_ (memory_iff schedule (fun x t => M.after x [] t = .accept) d)
  simp only [memoryWitness, Verified,
    false_implies, true_and, and_true, schedule, certificateLength, List.mem_cons,
    List.not_mem_nil, or_false]
  rfl

theorem both : LibraryFit ∧ MemoryFit :=
  ⟨library.mp speedup, memory.mp inMemorySpeedup⟩

#print axioms library
#print axioms memory
#print axioms both
#print axioms RamLinearTime.separation
end
end Widen.Original
