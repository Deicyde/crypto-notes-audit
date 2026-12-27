-- Appended to the source declarations by prefix.py.
variable {n t s j : Nat} {x y : List Bool} {P : List Instruction} {b c : Bool}

theorem step_eq (length : x.length = y.length)
    (agree : ∀ i < j, x[i]? = y[i]?) (C : Config)
    (small : ∀ r, C.reg r < j) (i : Instruction) :
    i.exec x C = i.exec y C := by
  cases i with
  | read dst a =>
    simp only [Instruction.exec, agree (C.get a) (small (C.addr a))]
  | length dst => simp only [Instruction.exec, length]
  | _ => rfl

theorem prefix_eq (length : x.length = y.length)
    (agree : ∀ i < j, x[i]? = y[i]?)
    (small : ∀ u < t, ∀ r, (run P x 0 u).reg r < j) :
    run P x 0 t = run P y 0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have past := ih fun u hu => small u (by omega)
    rw [run, run, ← past]
    split
    · exact step_eq length agree _ (small t (by omega)) _
    · rfl

theorem halted (done : P[(run P x 0 t).pc]? = some (.halt b)) (extra : Nat) :
    run P x 0 (t + extra) = run P x 0 t := by
  induction extra with
  | zero => rfl
  | succ e ih =>
    rw [Nat.add_succ, run, ih]
    simp only [done, Instruction.exec]

theorem opposite (length : x.length = y.length)
    (agree : ∀ i < j, x[i]? = y[i]?)
    (width : ∀ u ≤ t, ∀ r, (run P x 0 u).reg r < 2^s)
    (done : P[(run P x 0 t).pc]? = some (.halt b))
    (other : P[(run P y 0 n).pc]? = some (.halt c)) (diff : b ≠ c) :
    j < 2^s := by
  apply Nat.lt_of_not_ge
  intro h
  have same : run P x 0 t = run P y 0 t :=
    prefix_eq length agree fun u hu r => Nat.lt_of_lt_of_le (width u (by omega) r) (by omega)
  rw [same] at done
  have eq : run P y 0 t = run P y 0 n := by
    rw [← halted done n, Nat.add_comm, halted other t]
  rw [eq, other] at done
  cases done
  exact diff rfl

-- A RAM can itself have a zero-space branch. The answer depends on bit 0.
def first : List Instruction :=
  [.read (.direct 0) (.direct 0), .jumpIfZero (.direct 0) 3, .halt true, .halt false]

theorem first_halting (b : Bool) (xs : List Bool) :
    first[(run first (b :: xs) 0 2).pc]? = some (.halt b) := by
  cases b <;> rfl

theorem first_registers (b : Bool) (xs : List Bool) (u : Nat) (hu : u ≤ 2) (r : Nat) :
    (run first (b :: xs) 0 u).reg r =
      if u = 0 then 0 else if r = 0 then b.toNat else 0 := by
  match u with
  | 0 => simp [run, Config.initial, Pi.single]
  | 1 => simp [run, first, Config.initial, Pi.single, Config.put, Function.update,
               Config.addr, Config.get, Instruction.exec]
  | 2 =>
    cases b <;> simp [run, first, Config.initial, Pi.single, Config.put, Function.update,
                       Config.addr, Config.get, Instruction.exec]
  | _ + 3 => omega

theorem zero_forces_constant (done : P[(run P x 0 0).pc]? = some (.halt b))
    (other : P[(run P y 0 n).pc]? = some (.halt c)) : b = c := by
  have zero : P[(run P y 0 0).pc]? = some (.halt b) := done
  have same : run P y 0 n = run P y 0 0 := by simpa using halted zero n
  rw [same, zero] at other
  cases other
  rfl

#print axioms first_halting
#print axioms first_registers
#print axioms zero_forces_constant

#print axioms step_eq
#print axioms prefix_eq
#print axioms halted
#print axioms opposite
end RAM
end SatTimeSpace
