import Clock165

/-!
At a width of w bits, suppose both the early deadline and its certificate
length are multiples of the address count. If the second deadline doubles
the certificate length, the original two verifier contracts force the
source to give the same verdict at both deadlines. Only the nontrivial
direction (late acceptance implies early acceptance) is needed here.
-/

namespace RamLinearTime.Clock165.Collision

theorem take_ok {w m : ℕ} (y : List ℕ) (hy : y ∈ strings (2 ^ w) (2*m)) :
    y.take m ∈ strings (2 ^ w) m := by
  have len := hy.1
  refine ⟨by rw [List.length_take, len, min_eq_left (by omega)], ?_⟩
  exact fun _ h => hy.2 _ (List.mem_of_mem_take h)

theorem visible {w m : ℕ} (hm : 2^w ∣ m) (front suffix y : List ℕ)
    (len : y.length = 2*m) (i : BitVec w) :
    (front ++ y.take m ++ suffix).getD i.toNat 0 =
      (front ++ y ++ suffix).getD i.toNat 0 := by
  by_cases zero : m = 0
  · have nil : y = [] := List.length_eq_zero_iff.mp (by omega)
    simp [nil]
  have enough := Nat.le_of_dvd (by omega : 0 < m) hm
  have small : i.toNat < 2^w := i.isLt
  have hi : i.toNat < (front ++ y.take m).length := by
    rw [List.length_append, List.length_take, len]
    omega
  have eq : y = y.take m ++ y.drop m := (List.take_append_drop m y).symm
  conv => rhs; rw [eq, ← List.append_assoc, List.append_assoc (front ++ y.take m)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wrap {w t : ℕ} (ht : 2^w ∣ t) :
    BitVec.ofNat w t = BitVec.ofNat w (2*t) := by
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_zero_of_dvd ht,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right ht 2)]

namespace Lib
open Complexity.WordRAM

theorem same_run {w t m : ℕ} (ht : 2^w ∣ t) (hm : 2^w ∣ m)
    (p : Program) (x : Input) (y : List ℕ) (hy : y.length = 2*m) (u s : ℕ) :
    p.run w ([x.length,t] ++ x.entries ++ y.take m ++ [u]) [] s =
      p.run w ([x.length,2*t] ++ x.entries ++ y ++ [u]) [] s := by
  have len : BitVec.ofNat w ([x.length,t] ++ x.entries ++ y.take m ++ [u]).length =
      BitVec.ofNat w ([x.length,2*t] ++ x.entries ++ y ++ [u]).length := by
    rw [BitVec.toNat_eq]
    simp only [BitVec.toNat_ofNat, List.length_append, List.length_take, hy, List.length_cons, List.length_nil]
    rw [show 2*m = m+m from two_mul _, min_eq_left (by omega : m ≤ m+m),
      show 2 + x.entries.length + (m+m) + 1 = 2 + x.entries.length + m + 1 + m by omega,
      Nat.add_mod _ m (2^w), Nat.mod_eq_zero_of_dvd hm]
    simp only [Nat.add_zero, Nat.mod_mod]
  have cell (i : BitVec w) :
      BitVec.ofNat w (([x.length,t] ++ x.entries ++ y.take m ++ [u]).getD i.toNat 0) =
      BitVec.ofNat w (([x.length,2*t] ++ x.entries ++ y ++ [u]).getD i.toNat 0) := by
    rw [visible hm _ _ _ hy i]
    simp only [List.append_assoc]
    generalize i.toNat = j
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => exact wrap ht
      | succ _ => rfl
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [Program.run, ih]
    split
    · rename_i instr h
      cases instr <;> simp only [Instr.exec, cell, len]
    · rfl

theorem earlier (M V : Machine) (K : ℕ) (x : Input) {t m : ℕ}
    (ht : 2 ^ V.wordLength x.entries ∣ t) (hm : 2 ^ V.wordLength x.entries ∣ m)
    (v0 : Library.Body M V K x t m) (v1 : Library.Body M V K x (2*t) (2*m))
    (late : M.Outputs x.entries [1] (2*t)) : M.Outputs x.entries [1] t := by
  obtain ⟨y, hy, pass⟩ := v1.2.mp late
  apply v0.2.mpr
  have hz := take_ok y hy
  refine ⟨y.take m, hz, ?_⟩
  intro u hu
  rcases v0.1 _ hz u hu with a|b
  · exact a
  let w := V.wordLength x.entries
  have good : V.program.Outputs w ([x.length,2*t] ++ x.entries ++ y ++ [u]) [] [1] (K * (2*m)) := pass u hu
  unfold Program.Outputs at good
  rw [← same_run ht hm V.program x y hy.1 u _] at good
  have good' : V.program.Outputs w ([x.length,t] ++ x.entries ++ y.take m ++ [u]) [] [1] (K * (2*m)) := good
  have eq := Program.Outputs.unique b good'
  simp at eq

#print axioms same_run
#print axioms earlier
end Lib

namespace Mem
open InMemory

theorem same_run {w t m : ℕ} (ht : 2^w ∣ t) (hm : 2^w ∣ m)
    (p : Program) (x : Input) (y : List ℕ) (hy : y.length = 2*m) (u s : ℕ) :
    p.runOn w x [t,u] (y.take m) s = p.runOn w x [2*t,u] y s := by
  have reg : (fun r => BitVec.ofNat w ((x.length::[t,u]).getD r 0)) =
      (fun r => BitVec.ofNat w ((x.length::[2*t,u]).getD r 0)) := by
    funext r
    cases r with
    | zero => rfl
    | succ r =>
      cases r with
      | zero => exact wrap ht
      | succ _ => rfl
  have mem : (fun i : BitVec w => BitVec.ofNat w ((x.entries ++ y.take m).getD i.toNat 0)) =
      (fun i : BitVec w => BitVec.ofNat w ((x.entries ++ y).getD i.toNat 0)) := by
    funext i
    have eq := visible hm x.entries [] y hy i
    simp only [List.append_nil] at eq
    exact congrArg _ eq
  unfold Program.runOn
  rw [reg, mem]

theorem reject_stays (p : Program) (x : Input) (w d u s t : ℕ) (y : List ℕ)
    (reject : p.fetch (p.runOn w x [d,u] y s) = .reject) (le : s ≤ t) :
    p.fetch (p.runOn w x [d,u] y t) = .reject := by
  induction le with
  | refl => exact reject
  | @step t _ ih =>
    have step : p.runOn w x [d,u] y (t+1) =
        (p.fetch (p.runOn w x [d,u] y t)).exec (p.runOn w x [d,u] y t) :=
      Function.iterate_succ_apply' _ _ _
    rw [step, ih]
    exact ih

theorem earlier (M V : Machine) (K : ℕ) (x : Input) {t m : ℕ}
    (ht : 2 ^ ((V.factor+1)*(x.length.log2+1)) ∣ t)
    (hm : 2 ^ ((V.factor+1)*(x.length.log2+1)) ∣ m)
    (v0 : Memory.Body M V K x t m) (v1 : Memory.Body M V K x (2*t) (2*m))
    (late : M.after x [] (2*t) = .accept) : M.after x [] t = .accept := by
  obtain ⟨y, hy, pass⟩ := v1.2.mp late
  apply v0.2.mpr
  have hz := take_ok y hy
  refine ⟨y.take m, hz, ?_⟩
  intro u hu
  have answer := v0.1 _ hz u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at answer
  rcases answer with a|b
  · exact a
  let w := (V.factor+1)*(x.length.log2+1)
  have good : V.program.fetch (V.program.runOn w x [2*t,u] y (K * (2*m))) = .accept := pass u hu
  rw [← same_run ht hm V.program x y hy.1 u _] at good
  have bad := reject_stays V.program x w t u _ _ _ b (Nat.mul_le_mul_left K (by omega : m ≤ 2*m))
  rw [bad] at good
  contradiction

#print axioms same_run
#print axioms earlier
end Mem
end RamLinearTime.Clock165.Collision
