import MemoryPrefix

namespace Widen.Memory
open RamLinearTime RamLinearTime.InMemory
noncomputable section
variable {W : Nat} (c : Nat) (p : Program) (x : Input) (t u : Nat) (y : List Nat)

theorem run_add (q : Program) (a b : Nat) :
    q.runOn W x [t,u] y (a+b) = iterate165 (step q) b (q.runOn W x [t,u] y a) :=
  iter_add _ _ _ _

theorem initialized (nfits : x.length < 2^(c * bits x.length)) (wide : c * bits x.length < W) :
    let w := c * bits x.length
    Rel (prelude165 c).length (p.runOn w x [t,u % 2^w] (cut w y) 0)
      ((widen c p).runOn W x [t,u] y (3*bits x.length + 7)) := by
  intro w
  have h := Nat.le_of_lt wide
  have nn := Nat.lt_of_lt_of_le nfits (Nat.pow_le_pow_right (by decide) h)
  rw [show 3*bits x.length + 7 = 3+3*bits x.length+4 by omega,
    run_add, reach c p x t u y nn _ (Nat.le_refl _)]
  let a := frame (W := W) c x t u y (bits x.length)
  have ia : a.pc = 6 := ite_eq_right (Nat.lt_irrefl _)
  let b := (Instr.op .shiftLeft 0 3 5).exec a
  let d := (Instr.op .sub 0 0 3).exec b
  let e := (Instr.op .and 7 1 0).exec d
  let f := (Instr.op .and 8 2 0).exec e
  have start : iterate165 (step (widen c p)) 4 a = f := by
    have s₁ : step (widen c p) a = b := by rw [step,Program.fetch,ia]; rfl
    have s₂ : step (widen c p) b = d := by
      rw [step, Program.fetch, show b.pc = 7 by change a.pc+1 = 7;rw [ia]]; rfl
    have s₃ : step (widen c p) d = e := by
      rw [step, Program.fetch, show d.pc = 8 by change a.pc+1+1 = 8;rw [ia]]; rfl
    have s₄ : step (widen c p) e = f := by
      rw [step, Program.fetch, show e.pc = 9 by change a.pc+1+1+1 = 9;rw [ia]]; rfl
    simp only [iterate165,s₁,s₂,s₃,s₄]
  rw [start]
  refine ⟨?_,⟨?_,?_⟩,initial_memory h x.entries y,rfl⟩
  · change a.pc+1+1+1+1 = 10
    rw [ia]
  · exact mask_formula wide
  · intro j
    have eq : f.reg 0 = mask w W := mask_formula wide
    match j with
    | 0 => exact (BitVec.setWidth_ofNat_of_le_of_lt h nfits).symm
    | 1 =>
      change BitVec.ofNat W t &&& f.reg 0 = (BitVec.ofNat w t).setWidth W
      rw [eq, masked h, BitVec.setWidth_ofNat_of_le h]
    | 2 =>
      change BitVec.ofNat W u &&& f.reg 0 = (BitVec.ofNat w (u % 2^w)).setWidth W
      rw [eq, masked h, BitVec.setWidth_ofNat_of_le h, mod_cell]
    | j+3 =>
      change (0 : BitVec W) = (BitVec.ofNat w 0).setWidth W
      exact (BitVec.setWidth_zero W w).symm

def answer (q : Program) (W : Nat) (x : Input) (t : Nat) (y : List Nat) (u k : Nat) :=
  q.fetch (q.runOn W x [t,u] y k)

theorem transfer (nfits : x.length < 2^(c*bits x.length)) (wide : c*bits x.length < W)
    (k budget : Nat) (time : 3*bits x.length+7+2*k ≤ budget)
    (halt : answer p (c*bits x.length) x t (cut (c*bits x.length) y)
      (u % 2^(c*bits x.length)) k ∈ [.accept,.reject]) :
    answer (widen c p) W x t y u budget =
    answer p (c*bits x.length) x t (cut (c*bits x.length) y) (u % 2^(c*bits x.length)) k := by
  have r := initialized c p x t u y nfits wide
  have run := simulate (Nat.le_of_lt wide) (prelude165 c) p r k
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le time
  unfold answer
  rw [run_add,run_add]
  exact end_verdict (prelude165 c) p run halt extra

theorem deterministic (d : Nat) : Instr.guess d ∉ widen c p := by
  have body : Instr.guess d ∉ expand (pair (prelude165 c).length) p := by
    induction p with
    | nil => simp [expand]
    | cons i p ih => cases i <;> simp [expand, pair, ih]
  simp only [widen, compile, List.mem_append, body, or_false]
  simp [prelude165]

#print axioms initialized
#print axioms transfer
#print axioms deterministic
end
end Widen.Memory
