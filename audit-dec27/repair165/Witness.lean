import Costs
import Readback

/-! Quantify over whole witnesses. Supply the logarithm and ceiling by
their two integer properties. The source predicate A may be arbitrary. -/
namespace Widen
open RamLinearTime
noncomputable section

structure Schedule where
  star : Nat → Nat
  len : Nat → Nat → Nat
  bounds : ∀ t, 2 ≤ t → 0 < star t ∧ star t ≤ bits t
  ceil : ∀ C t, 2 ≤ t → ∀ b, len C t ≤ b ↔ C*t ≤ b*star t

variable (S : Schedule) (A : Input → Nat → Prop) (d : Nat)

theorem Schedule.zero {t : Nat} (ht : 2 ≤ t) : S.len 0 t = 0 :=
  Nat.eq_zero_of_le_zero ((S.ceil 0 t ht 0).mpr (by simp))

theorem Schedule.estimates {C t : Nat} {x : Input} (le : x.length ≤ t) (hc : 0 < C) :
    S.len C t ≤ C*t ∧ bits x.length ≤ 4*S.len C t := by
  have two := Nat.le_trans x.two_le le
  exact Costs.estimates (Nat.lt_of_lt_of_le (by decide) x.two_le) le hc
    (S.bounds t two).1 (S.bounds t two).2 (S.ceil C t two)

def memoryWitness (v : InMemory.Machine) (C K : Nat) (required : Prop) :=
  (∀ r, InMemory.Instr.guess r ∉ v.program) ∧
  (required → 0 < C ∧ 0 < K) ∧
  ∀ (x : Input) (t : Nat), x.length ≤ t → t ≤ x.length^d →
    let w := (v.factor+1)*bits x.length
    let m := S.len C t
    Verified w m (A x t) (memorySays v.program w x t (K*m)) ∧
    (required → x.length+m+3 < 2^w ∧ t < 2^w ∧
      ∀ y, legal w m y → ∀ u < 2^w, MemoryReads v.program w x t u y)

def libraryWitness (v : Complexity.WordRAM.Machine) (C K : Nat) (required : Prop) :=
  (required → 0 < C ∧ 0 < K) ∧
  ∀ (x : Input) (t : Nat), x.length ≤ t → t ≤ x.length^d →
    let w := v.wordLength x.entries
    let m := S.len C t
    Verified w m (A x t) (librarySays v.program w x t (K*m)) ∧
    (required → x.length+m+3 < 2^w ∧ t < 2^w ∧
      ∀ y, legal w m y → ∀ u < 2^w, LibraryReads w ([x.length,t] ++ x.entries ++ y ++ [u]))

def revisedK (C K : Nat) := if C = 0 then 0 else K

def memMachine (v : InMemory.Machine) (d C : Nat) : InMemory.Machine :=
  ⟨Memory.widen (v.factor+1) v.program, mult (v.factor+1) d (max C 1) - 1⟩

def libMachine (v : Complexity.WordRAM.Machine) (d C : Nat) : Complexity.WordRAM.Machine :=
  ⟨Library.widen (v.factor+1) v.program, mult (v.factor+1) d (max C 1) - 1⟩

theorem every_memory (v : InMemory.Machine) (C K : Nat)
    (old : memoryWitness S A d v C K False) :
    memoryWitness S A d (memMachine v d C) (max C 1) (cost (revisedK C K)) True := by
  refine ⟨Memory.deterministic _ _, fun _ => ⟨by omega, by unfold cost; omega⟩, ?_⟩
  intro x t lo hi
  let w := (v.factor+1)*bits x.length
  let m := S.len (max C 1) t
  have norm : Verified w m (A x t) (memorySays v.program w x t (revisedK C K*m)) := by
    have o := (old.2.2 x t lo hi).1
    by_cases h : C = 0
    · rw [h, S.zero (Nat.le_trans x.two_le lo)] at o
      rw [revisedK, ite_eq_left h]
      exact memory_zero_normalize _ _ _ o
    · unfold m
      rw [Nat.max_eq_left (by omega : 1 ≤ C), revisedK, ite_eq_right h]
      exact o
  obtain ⟨sm,lg⟩ := S.estimates lo (by omega : 0 < max C 1)
  obtain ⟨_,fit,good⟩ := memory_repair _ (Nat.succ_pos _) lo hi sm lg norm
  have multEq : (memMachine v d C).factor+1 = mult (v.factor+1) d (max C 1) :=
    Nat.sub_add_cancel (by unfold mult; omega)
  dsimp only
  rw [multEq]
  exact ⟨good, fun _ => ⟨Nat.lt_of_le_of_lt (by omega) fit, Nat.lt_of_le_of_lt (by omega) fit, fun y hy u hu => (readback fit _ y hy u hu).1⟩⟩

theorem every_library (v : Complexity.WordRAM.Machine) (C K : Nat)
    (old : libraryWitness S A d v C K False) :
    libraryWitness S A d (libMachine v d C) (max C 1) (cost K) True := by
  refine ⟨fun _ => ⟨by omega, by unfold cost; omega⟩, ?_⟩
  intro x t lo hi
  have o := (old.2 x t lo hi).1
  rw [source_bits] at o
  have h : 1 ≤ C := by
    by_cases z : C = 0
    · rw [z, S.zero (Nat.le_trans x.two_le lo)] at o
      exact (library_zero_impossible _ _ o).elim
    · omega
  obtain ⟨sm, lg⟩ := S.estimates lo h
  obtain ⟨fit,good⟩ := library_repair _ (Nat.succ_pos _) lo hi sm lg o
  have multEq : (libMachine v d C).factor+1 = mult (v.factor+1) d C := by
    change mult (v.factor+1) d (max C 1) - 1 + 1 = _
    rw [Nat.max_eq_left h, Nat.sub_add_cancel (by unfold mult; omega)]
  dsimp only
  rw [source_bits, multEq, Nat.max_eq_left h]
  exact ⟨good, fun _ => ⟨Nat.lt_of_le_of_lt (by omega) fit, Nat.lt_of_le_of_lt (by omega) fit, fun y hy u hu => (readback fit [] y hy u hu).2⟩⟩

theorem memory_iff :
    (∃ v C K, memoryWitness S A d v C K False) ↔
    (∃ v C K, memoryWitness S A d v C K True) := by
  constructor
  · rintro ⟨v,C,K,h⟩
    exact ⟨_,_,_,every_memory S A d v C K h⟩
  · rintro ⟨v,C,K,h⟩
    exact ⟨v,C,K,h.1,False.elim,fun x t lo hi => ⟨(h.2.2 x t lo hi).1,False.elim⟩⟩

theorem library_iff :
    (∃ v C K, libraryWitness S A d v C K False) ↔
    (∃ v C K, libraryWitness S A d v C K True) := by
  constructor
  · rintro ⟨v,C,K,h⟩
    exact ⟨_,_,_,every_library S A d v C K h⟩
  · rintro ⟨v,C,K,h⟩
    exact ⟨v,C,K,False.elim,fun x t lo hi => ⟨(h.2 x t lo hi).1,False.elim⟩⟩

#print axioms every_memory
#print axioms every_library
#print axioms memory_iff
#print axioms library_iff
end
end Widen
