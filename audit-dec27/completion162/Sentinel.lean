import Core

/-!
A second compiler for the same Script step relation. One unused register
field records a pending store. Query maps are zero on malformed arguments.
A step without a store writes a zero at the first unaddressable cell.
-/
namespace RamSpace.Sentinel
open Processor

variable {p : Script} {m w : ℕ} {x : List Bool}

/-- Reserve field m for the store indicator. -/
theorem reserve (h : NamesBelow p m) : NamesBelow p (m+1) :=
  ⟨h.two_le.trans (Nat.le_succ m), Nat.lt_succ_of_lt h.length, h.registers.trans (Nat.le_succ m),
   fun i hi => Nat.lt_succ_of_lt (h.destination i hi)⟩

def writes : Option Action → Bool
  | some (.store ..) => true
  | _ => false

def mark (m : ℕ) (s : Processor w) (b : Bool) : Processor w :=
  {s with reg := Function.update s.reg m (.ofNat w b.toNat)}

def clear (m : ℕ) (s : Processor w) : Processor w :=
  {s with reg := Function.update s.reg m 0}

theorem clean {s : Processor w} (below : s.Below m) (b : Bool) :
    clear m (mark m s b) = s := by
  have e := below.2 m le_rfl
  simp only [clear, mark, Function.update_idem, ← e, Function.update_eq_self]

theorem marked {s : Processor w} (below : s.Below m) (b : Bool) :
    (mark m s b).Below (m+1) := by
  refine ⟨Nat.lt_succ_of_lt below.1, fun r hr => ?_⟩
  exact (Function.update_of_ne (by omega : r ≠ m) _ _).trans (below.2 r (by omega))

def good (p : Script) (m : ℕ) (u : Long (m+1) w) : Bool :=
  let q := unpack (m+1) u
  decide (q.pc < m ∧ q.pack p (m+1) = u ∧ (q.reg m).toNat ≤ 1)

def code (p : Script) (m : ℕ) (s : Processor w) (b : Bool) : Long (m+1) w :=
  (mark m s b).pack p (m+1)

def key (m : ℕ) (u : Long (m+1) w) := (unpack (m+1) u).reg m

def original (m : ℕ) (u : Long (m+1) w) := clear m (unpack (m+1) u)

theorem decode (h : NamesBelow p m) (pos : 0 < w) {s : Processor w} (below : s.Below m) (b : Bool) :
    good p m (code p m s b) = true ∧ original m (code p m s b) = s ∧
      (key m (code p m s b)).toNat = b.toNat := by
  have lt : b.toNat < 2 ^ w := lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right two_pos pos)
  simp only [good, original, key, code, unpack_pack (reserve h) pos (marked below b), clean below]
  simp [mark, below.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, Nat.le_of_lt_succ b.toNat_lt]

def dummy (m w : ℕ) : Long (m+1) w := .ofNat _ (2^w)

theorem not_dummy (h : NamesBelow p m) (pos : 0 < w) (α : Word w) :
    pad (m+1) α ≠ dummy m w := by
  have big : w < (m+1+4)*(m+1)*w :=
    Nat.lt_of_lt_of_le (show w < 2*w by omega)
      (Nat.mul_le_mul_right w ((show 2 ≤ m+1+4 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))))
  intro eq
  have same := congrArg BitVec.toNat eq
  rw [toNat_pad (reserve h), dummy, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) big)] at same
  exact α.isLt.ne same

def compile (p : Script) (m w : ℕ) (x : List Bool) : Machine ((m+1+4)*(m+1)*w) where
  start := code p m (start (p.start w x)) false
  init a := if a.toNat < 2^w then (machine p (m+1) w x).init a else 0
  raddr u := if good p m u then
      let s := original m u
      pad (m+1) (s.source p.code[s.pc]?)
    else 0
  next u v := if good p m u ∧ v.toNat < 2^w then
      let s := original m u
      let i := p.code[s.pc]?
      code p m (s.exec x (.ofNat w v.toNat) i) (writes i)
    else 0
  waddr u := if good p m u then
      if (key m u).toNat = 1 then pad (m+1) (original m u).address else dummy m w
    else 0
  wdata u := if good p m u ∧ (key m u).toNat = 1 then pad (m+1) (original m u).data else 0

def tag (p : Script) (w : ℕ) (x : List Bool) : ℕ → Bool
  | 0 => false
  | t+1 => writes p.code[(Processor.run p w x t).pc]?

theorem quiet {t : ℕ} (q : tag p w x (t+1) = false) (α : Word w) :
    (p.run w x (t+1)).mem α = (p.run w x t).mem α := by
  have pc := (tracks_run p w x t).pc
  rw [tag, pc] at q
  rw [Script.run]
  rcases e : p.code[(p.run w x t).pc]? with _ | i
  · rfl
  cases i <;> first | rfl | simp [e, writes] at q

#print axioms clean
#print axioms decode
#print axioms not_dummy
#print axioms quiet

theorem follow (h : NamesBelow p m) (pos : 0 < w) (x : List Bool) (t : ℕ) :
    (compile p m w x).state t = code p m (Processor.run p w x t) (tag p w x t) ∧
      ∀ α, (compile p m w x).memory t (pad (m+1) α) = pad (m+1) ((p.run w x t).mem α) := by
  induction t with
  | zero =>
    refine ⟨rfl, fun α => ?_⟩
    change (if (pad (m+1) α).toNat < 2^w then (machine p (m+1) w x).init (pad (m+1) α) else 0) = _
    rw [ite_eq_left (by rw [toNat_pad (reserve h)]; exact α.isLt)]
    exact (run_machine (reserve h) pos (x := x) 0).2 α
  | succ t ih =>
    let C := compile p m w x
    obtain ⟨valid, saved, _⟩ := decode h pos (below_run (x := x) h t) (tag p w x t)
    have state : C.state (t+1) = code p m (Processor.run p w x (t+1)) (tag p w x (t+1)) := by
      change C.next (C.state t) (C.memory t (C.raddr (C.state t))) = _
      let s := Processor.run p w x t
      let a := s.source p.code[s.pc]?
      have addr : C.raddr (C.state t) = pad (m+1) a := by
        rw [show C.state t = _ from ih.1]
        simp only [C, compile, valid, saved, ite_true]
        rfl
      rw [addr, show C.memory t (pad (m+1) a) = _ from ih.2 a, show C.state t = _ from ih.1]
      simp only [C, compile, valid, saved, true_and, toNat_pad (reserve h), BitVec.isLt,
        ite_true]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl
    refine ⟨state, fun α => ?_⟩
    change Function.update (C.memory t) (C.waddr (C.state (t+1))) (C.wdata (C.state (t+1))) (pad (m+1) α) = _
    obtain ⟨valid', saved', bit⟩ := decode h pos (below_run (x := x) h (t+1)) (tag p w x (t+1))
    rw [Function.update_apply, state]
    have now : C.memory t (pad (m+1) α) = _ := ih.2 α
    rw [now]
    cases active : tag p w x (t+1) with
    | false =>
      rw [active] at valid' saved' bit
      simp only [C, compile, valid', bit, ite_true, Bool.toNat_false, Nat.zero_ne_one, ite_false,
        not_dummy h pos α, quiet active]
    | true =>
      rw [active] at valid' saved' bit
      simp only [C, compile, valid', saved', bit, Bool.toNat_true, ite_true, and_self]
      rw [mem_succ, apply_ite (pad (m+1))]
      simp only [BitVec.toNat_eq (x := pad (m+1) α), toNat_pad (reserve h), ← BitVec.toNat_eq]

theorem halts (h : NamesBelow p m) (pos : 0 < w) (x : List Bool) (b : Bool) (t : ℕ) :
    (compile p m w x).HaltsWith b t ↔ (machine p (m+1) w x).HaltsWith b t := by
  have flag (i : ℕ) :
      ((compile p m w x).state i).getLsbD 0 = ((machine p (m+1) w x).state i).getLsbD 0 := by
    rw [(follow h pos x i).1, (run_machine (reserve h) pos (x := x) i).1, code,
      (getLsbD_pack (reserve h) pos (marked (below_run h i) _)).1,
      (getLsbD_pack (reserve h) pos (below_run (reserve h) i)).1]
    rfl
  have output (i : ℕ) :
      ((compile p m w x).state i).getLsbD 1 = ((machine p (m+1) w x).state i).getLsbD 1 := by
    rw [(follow h pos x i).1, (run_machine (reserve h) pos (x := x) i).1, code,
      (getLsbD_pack (reserve h) pos (marked (below_run h i) _)).2,
      (getLsbD_pack (reserve h) pos (below_run (reserve h) i)).2]
    rfl
  simp only [Machine.HaltsWith, flag, output]

theorem answer (h : NamesBelow p m) (pos : 0 < w) {b : Bool} {t : ℕ} (given : p.Answers w x b t) :
    (compile p m w x).HaltsWith b t :=
  (halts h pos x b t).mpr (haltsWith_machine (reserve h) pos given)

def five (lo hi mem : Formula) : Script where
  code := [.load 0 2, .store 3 3, .store 3 3, .store 3 3, .print 1]
  registers := [lo, hi]
  memory := mem

theorem names_five (lo hi mem : Formula) : NamesBelow (five lo hi mem) 8 := by
  refine ⟨by decide, by simp [five], by simp [five], fun i hi' => ?_⟩
  simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hi'
  rcases hi' with rfl | rfl | rfl | rfl | rfl <;> decide

theorem five_steps (lo hi mem : Formula) (high : hi.eval (w := 2) x (fun _ => 0) = 1) :
    (compile (five lo hi mem) 8 2 x).HaltsWith true 5 := by
  apply answer (names_five lo hi mem) (by decide)
  refine ⟨by exact le_rfl, ?_⟩
  change [(hi.eval (w := 2) x (fun _ => 0)).toNat] = _
  rw [high]
  rfl

#print axioms follow
#print axioms halts
#print axioms answer
#print axioms names_five
#print axioms five_steps
end RamSpace.Sentinel
