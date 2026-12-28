import MemoryResult
import LibraryResult

/-! Assembly for the two Theorem 1.3 interfaces. A abstracts the source's
timed acceptance proposition. The only two certificate-length estimates
needed are explicit hypotheses of the two repair theorems. -/
namespace Widen
open RamLinearTime
noncomputable section

abbrev Says := List Nat → Nat → Bool → Prop

def Verified (w m : Nat) (A : Prop) (P : Says) :=
  (∀ y, legal w m y → ∀ u < 2^w, P y u true ∨ P y u false) ∧
  (A ↔ ∃ y, legal w m y ∧ ∀ u < 2^w, P y u true)

theorem up {w W m : Nat} {A : Prop} {P Q : Says} (wide : w ≤ W) (old : Verified w m A P)
    (run : ∀ y u b, P (cut w y) (u % 2^w) b → Q y u b)
    (unique : ∀ y u, Q y u false → ¬Q y u true) : Verified W m A Q := by
  have halt (y : List Nat) (ok : legal W m y) (u : Nat) :=
    old.1 (cut w y) (cut_legal ok.1) (u%2^w) (Nat.mod_lt _ (Nat.two_pow_pos _))
  constructor
  · intro y ok u _
    exact (halt y ok u).imp (run y u true) (run y u false)
  · rw [old.2, certificate_transfer wide m (fun y u => P y u true)]
    constructor
    · rintro ⟨y,ok,all⟩
      exact ⟨y,ok,fun u hu => run y u true (all u hu)⟩
    · rintro ⟨y,ok,all⟩
      refine ⟨y,ok,fun u hu => ?_⟩
      exact (halt y ok u).resolve_right fun no => unique y u (run y u false no) (all u hu)

def memorySays (p : InMemory.Program) (w : Nat) (x : Input) (t k : Nat) : Says :=
  fun y u b => Memory.answer p w x t y u k = if b then .accept else .reject

def librarySays (p : Complexity.WordRAM.Program) (w : Nat) (x : Input) (t k : Nat) : Says :=
  fun y u b => p.Outputs w ([x.length,t] ++ x.entries ++ y ++ [u]) [] [b.toNat] k

def mult (c d C : Nat) := c+d+C+4
def cost (K : Nat) := 2*K+21

theorem n_fits (n : Nat) {c : Nat} (hc : 0 < c) : n < 2^(c*bits n) :=
  Nat.lt_of_lt_of_le Nat.lt_log2_self <| Nat.pow_le_pow_right (by decide) <|
    Nat.le_mul_of_pos_left (bits n) hc

variable {c d C K m t : Nat} {x : Input} {A : Prop}

theorem memory_repair (p : InMemory.Program) (hc : 0 < c)
    (lo : x.length ≤ t) (hi : t ≤ x.length^d)
    (sm : m ≤ C*t) (lg : bits x.length ≤ 4*m)
    (old : Verified (c*bits x.length) m A (memorySays p (c*bits x.length) x t (K*m))) :
    let W := mult c d C * bits x.length
    (∀ r, InMemory.Instr.guess r ∉ Memory.widen c p) ∧
    x.length+t+m+3 < 2^W ∧
    Verified W m A (memorySays (Memory.widen c p) W x t (cost K*m)) := by
  intro W
  obtain ⟨wide,fit⟩ := room (c := c) x.two_le Nat.lt_log2_self lo hi sm
  refine ⟨Memory.deterministic c p, fit, up (Nat.le_of_lt wide) old ?_ ?_⟩
  · intro y u b v
    have bound := (budget (Nat.succ_pos _) lg K).1
    have time : 3*bits x.length+7+2*(K*m) ≤ cost K*m := Nat.le_of_succ_le bound
    have h : Memory.answer p (c*bits x.length) x t (cut (c*bits x.length) y)
        (u%2^(c*bits x.length)) (K*m) ∈ [.accept,.reject] := by
      unfold memorySays at v
      rw [v]
      cases b <;> simp
    exact (Memory.transfer c p x t u y (n_fits _ hc) wide _ _ time h).trans v
  · intro y u no yes
    change _ = InMemory.Instr.accept at yes
    change _ = InMemory.Instr.reject at no
    rw [no] at yes
    contradiction

theorem library_repair (p : Complexity.WordRAM.Program) (hc : 0 < c)
    (lo : x.length ≤ t) (hi : t ≤ x.length^d)
    (sm : m ≤ C*t) (lg : bits x.length ≤ 4*m)
    (old : Verified (c*bits x.length) m A (librarySays p (c*bits x.length) x t (K*m))) :
    let W := mult c d C * bits x.length
    x.length+t+m+3 < 2^W ∧
    Verified W m A (librarySays (Library.widen c p) W x t (cost K*m)) := by
  intro W
  obtain ⟨wide,fit⟩ := room (c := c) x.two_le Nat.lt_log2_self lo hi sm
  refine ⟨fit, up (Nat.le_of_lt wide) old ?_ ?_⟩
  · intro y u b v
    have bound := (budget (Nat.succ_pos _) lg K).2
    have time : 4*bits x.length+5+2*(K*m) ≤ cost K*m := by unfold cost; unfold bits at bound ⊢; omega
    exact Library.transfer c p x.length (Nat.lt_of_lt_of_le (by decide) x.two_le)
      (n_fits _ hc) wide t u x.entries y _ _ time _ v
  · intro y u no yes
    have clash : [Bool.toNat false] = [Bool.toNat true] := no.2.symm.trans yes.2
    contradiction

theorem library_zero_impossible (p : Complexity.WordRAM.Program) (w : Nat) :
    ¬Verified w 0 A (librarySays p w x t (K*0)) := by
  intro v
  have h := v.1 [] ⟨rfl, by simp⟩ 0 (Nat.two_pow_pos _)
  rw [Nat.mul_zero] at h
  rcases h with yes|no
  · have clash := yes.2; contradiction
  · have clash := no.2; contradiction

/-- With zero budget, the initial instruction alone decides. Change only
the length of the certificate, keeping a zero budget until compilation. -/
theorem memory_zero_normalize (p : InMemory.Program) (w m' : Nat)
    (old : Verified w 0 A (memorySays p w x t (K*0))) :
    Verified w m' A (memorySays p w x t (0*m')) := by
  rw [Nat.mul_zero] at old
  rw [Nat.zero_mul]
  have empty : legal w 0 [] := ⟨rfl,by simp⟩
  have padded : legal w m' (List.replicate m' 0) := by
    refine ⟨List.length_replicate, ?_⟩
    intro a ha
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha
    exact Nat.two_pow_pos _
  have u0 := Nat.two_pow_pos w
  refine ⟨fun _ _ _ _ => old.1 [] empty 0 u0, ?_⟩
  rw [old.2]
  constructor
  · rintro ⟨y,_,yes⟩
    exact ⟨_,padded,fun _ _ => yes 0 u0⟩
  · rintro ⟨y,_,yes⟩
    exact ⟨_,empty,fun _ _ => yes 0 u0⟩

#print axioms up
#print axioms memory_repair
#print axioms library_repair
#print axioms library_zero_impossible
#print axioms memory_zero_normalize
end
end Widen
