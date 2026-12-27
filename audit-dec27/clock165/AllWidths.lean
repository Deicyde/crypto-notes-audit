import Collision
import Window
import Compare
import MemoryCounter

/-! Fixed source programs, independent of d. For both interfaces
even the power-of-two version forces a multiplier of at least d.
The library has a matching fixed checker with only its width changed. -/

namespace RamLinearTime.Clock165.AllWidths
open Complexity.WordRAM

def scheduled (d : ℕ) (P : Input → ℕ → Prop) : Prop :=
  ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d → (∃ a : ℕ, t = 2^a) → P x t

def source : Machine := ⟨Audit165.Ripple.code, 0⟩
def checker (d : ℕ) : Machine := ⟨Audit165.Ripple.check, d-1⟩

private theorem source_input {a n : ℕ} (four : 4 ≤ a) (fits : a < n) :
    ∃ x : Input, x.length = n ∧ ¬source.Outputs x.entries [1] (2^a) ∧
      source.Outputs x.entries [1] (2*2^a) := by
  let xs := (a-3) :: List.replicate (n-1) 0
  have len : xs.length = n := by simp only [xs, List.length_cons, List.length_replicate]; omega
  have small : ∀ b ∈ xs, b < xs.length := by
    intro b hb
    simp only [xs, List.mem_cons, List.mem_replicate] at hb
    omega
  let x : Input := ⟨xs, by omega, small⟩
  refine ⟨x, len, ?_⟩
  have wide : source.wordLength x.entries = n.log2+1 := by
    rw [Machine.wordLength, Input.scale_eq, show x.length = n from len]
    simp [source]
  simp only [Machine.Outputs, wide]
  exact Audit165.Ripple.power_pair four (Nat.lt_trans fits Nat.lt_log2_self) _

private theorem both {d n t : ℕ} {P : Input → ℕ → Prop} (use : scheduled d P)
    (x : Input) (len : x.length = n) (lo : n ≤ t) (hi : 2*t ≤ n^d)
    (power : ∃ a : ℕ, t = 2^a) : P x t ∧ P x (2*t) := by
  have twice : ∃ a : ℕ, 2*t = 2^a := by
    obtain ⟨a, ha⟩ := power
    exact ⟨a+1, by rw [ha, pow_succ']⟩
  exact ⟨use x t (by omega) (by rw [len]; omega) power,
    use x (2*t) (by omega) (by rw [len]; exact hi) twice⟩

theorem library_lower {d : ℕ} (hd : 2 ≤ d) (V : Machine) (C K : ℕ)
    (ok : scheduled d fun x t => Library.Body source V K x t (certificateLength C t)) :
    d ≤ V.factor+1 := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨n,t,_,lo,hi,⟨a,power,four,fits⟩,wide⟩ := Window.exists_pair d hd
  obtain ⟨x,len,early,late⟩ := source_input four fits
  obtain ⟨first,last⟩ := both ok x len lo hi ⟨a,power⟩
  obtain ⟨q,_,ht,lens⟩ := wide (V.factor+1) (Nat.succ_pos _) small
  rw [(lens C).1] at first
  rw [(lens C).2] at last
  have w : V.wordLength x.entries = (V.factor+1)*(n.log2+1) := by
    rw [Machine.wordLength, Input.scale_eq, len]
  rw [← w] at first last ht
  rw [← power] at early late
  exact early (Collision.Lib.earlier source V K x ht
    (dvd_mul_of_dvd_left (dvd_mul_left _ q) C) first last late)

theorem memory_lower {d : ℕ} (hd : 2 ≤ d) (V : InMemory.Machine) (C K : ℕ)
    (ok : scheduled d fun x t => Memory.Body Audit165.MemoryRipple.source V K x t (certificateLength C t)) :
    d ≤ V.factor+1 := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨n,t,_,lo,hi,⟨a,power,four,fits⟩,wide⟩ := Window.exists_pair d hd
  obtain ⟨x,len,early,late⟩ := Audit165.MemoryRipple.exists_input four fits
  obtain ⟨first,last⟩ := both ok x len lo hi ⟨a,power⟩
  obtain ⟨q,_,ht,lens⟩ := wide (V.factor+1) (Nat.succ_pos _) small
  rw [(lens C).1] at first
  rw [(lens C).2] at last
  rw [← len] at ht first last
  rw [← power] at early late
  exact early (Collision.Mem.earlier Audit165.MemoryRipple.source V K x ht
    (dvd_mul_of_dvd_left (dvd_mul_left _ q) C) first last late)

theorem library_upper {d : ℕ} (hd : 2 ≤ d) (x : Input) (t : ℕ)
    (lo : x.length ≤ t) (hi : t ≤ x.length^d) :
    Library.Body source (checker d) 13 x t (certificateLength 1 t) := by
  let m := certificateLength 1 t
  have two : 2 ≤ x.length := x.two_le
  have pos : 1 ≤ m := by
    by_contra! bad
    have lim := (certificateLength_le_iff (two.trans lo) (C := 1) (m := 0)).mp
      (show certificateLength 1 t ≤ 0 by change m ≤ 0; omega)
    rw [Nat.one_mul, Nat.zero_mul] at lim
    omega
  let w := (checker d).wordLength x.entries
  have width : w = d*(x.length.log2+1) := by
    unfold w
    rw [Machine.wordLength, Input.scale_eq]
    change (d-1+1)*(x.length.log2+1) = _
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have provide (y : List ℕ) (u : ℕ) :
      let answersBit := fun a => (checker d).program.Outputs w
        ([x.length,t] ++ x.entries ++ y ++ [u]) [] [a] (13*m)
      (answersBit 1 ∨ answersBit 0) ∧ (source.Outputs x.entries [1] t ↔ answersBit 1) := by
    have sw : source.wordLength x.entries = x.length.log2+1 := by
      rw [Machine.wordLength, Input.scale_eq]
      simp [source]
    dsimp only
    rw [Machine.Outputs, sw, width]
    cases eq : x.entries with
    | nil => have l : x.length = 0 := by change x.entries.length = 0; rw [eq]; rfl
             omega
    | cons k xs =>
      have hk : k < x.length := x.small k (by rw [eq]; exact List.mem_cons_self ..)
      exact Audit165.Ripple.full_check two hd hi hk pos xs (xs ++ y ++ [u])
  constructor
  · exact fun y _ u _ => (provide y u).1
  · constructor
    · intro yes
      refine ⟨List.replicate m 0, ⟨List.length_replicate, ?_⟩, fun u _ => (provide _ u).2.mp yes⟩
      intro z hz
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hz
      exact Nat.two_pow_pos _
    · rintro ⟨y,_,all⟩
      exact (provide y 0).2.mpr (all 0 (Nat.two_pow_pos _))

theorem exact_minimum {d : ℕ} (hd : 2 ≤ d) :
    (checker d).factor+1 = d ∧
    (∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length^d →
      Library.Body source (checker d) 13 x t (certificateLength 1 t)) ∧
    (∀ (V : Machine) (C K : ℕ),
      (scheduled d fun x t => Library.Body source V K x t (certificateLength C t)) →
        d ≤ V.factor+1) :=
  ⟨Nat.sub_add_cancel (by omega : 1 ≤ d), library_upper hd, library_lower hd⟩

#print axioms library_lower
#print axioms memory_lower
#print axioms library_upper
#print axioms exact_minimum
end RamLinearTime.Clock165.AllWidths
