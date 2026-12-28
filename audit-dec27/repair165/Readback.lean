import Repair
import WordSource

namespace Widen
open RamLinearTime Complexity.WordRAM
noncomputable section

theorem scale_eq (x : Input) : scale x.entries = x.length := by
  have bound (xs : List Nat) (h : ∀ i ∈ xs, i < x.length) :
      xs.foldr max x.length = x.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.foldr_cons, ih (fun j hj => h j (List.mem_cons_of_mem i hj))]
      exact Nat.max_eq_right (Nat.le_of_lt (h i (List.mem_cons.mpr (.inl rfl))))
  exact bound x.entries x.small

theorem source_bits (p : Machine) (x : Input) :
    p.wordLength x.entries = (p.factor+1)*bits x.length := by
  rw [Machine.wordLength, scale_eq]

-- The readback obligations used in the earlier note-165/fits audit.
def MemoryReads (p : InMemory.Program) (w : Nat) (x : Input) (t u : Nat) (y : List Nat) : Prop :=
  let s := p.runOn w x [t,u] y 0
  (s.reg 0).toNat = x.length ∧ (s.reg 1).toNat = t ∧ (s.reg 2).toNat = u ∧
  ∀ i (hi : i < (x.entries ++ y).length), ∃ a : BitVec w, a.toNat = i ∧
    (s.mem a).toNat = (x.entries ++ y)[i]

def LibraryReads (w : Nat) (z : List Nat) : Prop :=
  (∀ c : Config w, (((Instr.length 0).exec z c).reg 0).toNat = z.length) ∧
  ∀ i (hi : i < z.length), ∃ a : BitVec w, a.toNat = i ∧
    ∀ c : Config w, c.reg 1 = a → (((Instr.input 0 1).exec z c).reg 0).toNat = z[i]

theorem readback {x : Input} {t m w : Nat} (fit : x.length+t+m+3 < 2^w)
    (p : InMemory.Program) (y : List Nat) (hy : legal w m y) (u : Nat) (hu : u < 2^w) :
    MemoryReads p w x t u y ∧ LibraryReads w ([x.length,t] ++ x.entries ++ y ++ [u]) := by
  let z := [x.length,t] ++ x.entries ++ y ++ [u]
  have n : x.length < 2^w := by omega
  have tf : t < 2^w := by omega
  have len : (x.entries ++ y).length < 2^w := by
    rw [List.length_append, hy.1]; change x.length + m < 2^w; omega
  have sm : ∀ a ∈ x.entries ++ y, a < 2^w := by
    intro a ha
    rcases List.mem_append.mp ha with hv|hv
    · exact Nat.lt_trans (x.small a hv) n
    · exact hy.2 a hv
  constructor
  · refine ⟨Nat.mod_eq_of_lt n, Nat.mod_eq_of_lt tf, Nat.mod_eq_of_lt hu, ?_⟩
    intro i hi
    have addr : (BitVec.ofNat w i).toNat = i := Nat.mod_eq_of_lt (Nat.lt_trans hi len)
    refine ⟨BitVec.ofNat w i, addr, ?_⟩
    change (BitVec.ofNat w ((x.entries ++ y).getD (BitVec.ofNat w i).toNat 0)).toNat = _
    rw [addr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact Nat.mod_eq_of_lt (sm _ (List.getElem_mem hi))
  · have len' : z.length < 2^w := by
      rw [show z.length = x.length+m+3 by simp [z, Input.length, hy.1]; omega]; omega
    have sm' : ∀ a ∈ z, a < 2^w := by
      intro a ha
      simp only [z,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with (((h|h)|h)|h)|h
      · exact h.symm ▸ n
      · exact h.symm ▸ tf
      · exact Nat.lt_trans (x.small a h) n
      · exact hy.2 a h
      · exact h.symm ▸ hu
    refine ⟨fun _ => Nat.mod_eq_of_lt len', ?_⟩
    intro i hi
    have addr : (BitVec.ofNat w i).toNat = i := Nat.mod_eq_of_lt (Nat.lt_trans hi len')
    refine ⟨BitVec.ofNat w i, addr, fun a ha => ?_⟩
    change (BitVec.ofNat w (z.getD (a.reg 1).toNat 0)).toNat = z[i]'hi
    rw [ha, addr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact Nat.mod_eq_of_lt (sm' _ (List.getElem_mem hi))

#print axioms scale_eq
#print axioms source_bits
#print axioms readback
end
end Widen
