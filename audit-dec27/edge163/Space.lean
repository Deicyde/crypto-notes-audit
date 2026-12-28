import Pinned

namespace SatTimeSpace.Edge
open RAM Operand

def scan : List Instruction :=
  [.length (.direct 0), .const (.direct 1) 1, .jumpIfZero (.direct 0) 7,
   .bin .sub (.direct 0) (.direct 0) (.direct 1), .read (.direct 2) (.direct 0),
   .jumpIfZero (.direct 2) 2, .halt true, .halt false]

def Safe (s : ℕ) (C : Config) := ∀ r, C.reg r ≤ s ∧ (C.reg r ≠ 0 → r < 3)

theorem write {s : ℕ} {C : Config} {r v : ℕ} (h : Safe s C)
    (hr : r < 3) (hv : v ≤ s) : Safe s (C.put (.direct r) v) := by
  intro i
  by_cases eq : i = r
  · subst i
    simpa [Config.put, Config.addr] using (show v ≤ s ∧ (v ≠ 0 → r < 3) from ⟨hv,fun _ => hr⟩)
  · simpa [Config.put, Config.addr, eq] using h i

theorem safe (x : List Bool) {s : ℕ} (big : x.length + 2 ≤ s) (t : ℕ) :
    Safe s (run scan x 0 t) := by
  induction t with
  | zero => simp [run, Safe, Config.initial]
  | succ t ih =>
    rw [run]
    generalize run scan x 0 t = C at *
    cases e : scan[C.pc]? with
    | none => exact ih
    | some i =>
      have mem := List.mem_of_getElem? e
      simp only [scan, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact write ih (by omega) (by omega)
      · exact write ih (by omega) (by omega)
      · exact ih
      · exact write ih (by omega) (Nat.le_trans (Nat.sub_le _ _) (ih 0).1)
      · have small : (x[C.reg 0]?.elim 2 Bool.toNat) ≤ s := by
          cases x[C.reg 0]? with
          | none => change 2 ≤ s; omega
          | some b =>
            cases b with
            | false => exact Nat.zero_le s
            | true => change 1 ≤ s; omega
        exact write ih (by omega) small
      · exact ih
      · exact ih
      · exact ih

theorem space (x : List Bool) {s : ℕ} (cells : 3 ≤ s) (bits : x.length + 2 < 2^s) (t : ℕ) :
    (run scan x 0 t).InSpace s := by
  have h := safe x (Nat.le_refl _) t
  exact ⟨Set.Nat.encard_range s ▸ Set.encard_le_encard fun r used => ((h r).2 used).trans_le cells,
    fun r => (h r).1.trans_lt bits⟩

#print axioms write
#print axioms safe
#print axioms space
end SatTimeSpace.Edge
