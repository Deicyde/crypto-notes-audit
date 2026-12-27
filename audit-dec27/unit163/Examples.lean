namespace SatTimeSpace.Audit163
open RAM

theorem mixed {M : Model} {P : M.Program} {x y : List Bool} {T U s : ℕ}
    (no : M.Answers P x false T 0) (yes : M.Answers P y true U s) (pad : Bool) :
    ¬Sim M pad false := by
  intro sim
  have e := necessary sim P x false T 0 no (.inr rfl) y true U s yes
  cases e

def first : List Instruction :=
  [.read (.direct 0) (.direct 0), .jumpIfZero (.direct 0) 3, .halt true, .halt false]

theorem registers (b : Bool) (xs : List Bool) {t r : ℕ} (ht : t ≤ 2) :
    (run first (b :: xs) 0 t).reg r = if t = 0 then 0 else if r = 0 then b.toNat else 0 := by
  have casesT : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases casesT with rfl | rfl | rfl <;>
    simp [run, first, Config.initial, Instruction.exec, Config.put, Config.get, Config.addr,
      Function.update_apply]

theorem final_pc (b : Bool) (xs : List Bool) :
    first[(run first (b :: xs) 0 2).pc]? = some (.halt b) := by
  cases b <;> rfl

theorem ram_answers (b : Bool) (xs : List Bool) :
    RAM.Answers first (b :: xs) b 2 b.toNat := by
  refine ⟨final_pc b xs, fun t ht => ?_⟩
  cases b with
  | false =>
    have e : (run first (false :: xs) 0 t).reg = 0 := by
      funext r
      simp [registers false xs ht]
    simp [Config.InSpace, e]
  | true =>
    constructor
    · change _ ≤ (↑(1 : ℕ) : ENat)
      rw [Nat.cast_one, Set.encard_le_one_iff]
      intro r s hr hs
      simp [Function.mem_support, registers true xs ht] at hr hs
      grind
    · intro r
      rw [registers true xs ht]
      simp only [Bool.toNat_true]
      split
      · decide
      · split <;> decide

theorem raw_ram (xs : List Bool) (pad : Bool) : ¬Sim RAM pad false :=
  mixed (ram_answers false xs) (ram_answers true xs) pad

def logtime (x : List Bool) := ∑ t ∈ Finset.range 2, logCost first x t

theorem log_answers (b : Bool) (xs : List Bool) :
    logCostRAM.Answers first (b :: xs) b (logtime (b :: xs)) b.toNat := by
  refine ⟨2, final_pc b xs, le_rfl, fun t ht => ?_⟩
  rw [finsum_eq_single _ 0]
  · rw [registers b xs ht]
    split <;> cases b <;> decide
  · intro r ne
    rw [registers b xs ht]
    simp only [ne, ↓reduceIte, ite_self]
    rfl

theorem raw_log (xs : List Bool) (pad : Bool) : ¬Sim logCostRAM pad false :=
  mixed (log_answers false xs) (log_answers true xs) pad

def scan : TM.Machine where
  states := 1
  symbols := 0
  tapes := 0
  start := 0
  action _ input _ := ⟨.inr (input.getD false), Fin.elim0, .stay, Fin.elim0⟩

theorem tm_answers (b : Bool) (xs : List Bool) :
    randomAccessTM.Answers scan (b :: xs) b 1 0 :=
  ⟨rfl, fun _ _ k => Fin.elim0 k⟩

theorem raw_tm (xs : List Bool) (pad : Bool) : ¬Sim randomAccessTM pad false :=
  mixed (tm_answers false xs) (tm_answers true xs) pad

open Complexity.WordRAM in
def readWord : Program := [.const 0 1, .input 0 0, .print 0]

theorem no_store (w : ℕ) (x : List ℕ) : readWord.UsesSpace w x [] 0 := by
  intro t i _
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Complexity.WordRAM.Program.run]
    generalize eq : readWord.run w x [] t = c at *
    rcases hc : c.pc with _ | n
    · exact ih
    · rcases n with _ | n
      · exact ih
      · rcases n with _ | n
        · exact ih
        · exact ih

theorem word_answers (b : Bool) : wordRAM.Answers (readWord, 1) [b] b 3 0 := by
  refine ⟨?_, no_store _ _⟩
  cases b <;> exact ⟨le_rfl, rfl⟩

theorem raw_word (pad : Bool) : ¬Sim wordRAM pad false :=
  mixed (word_answers false) (word_answers true) pad

#print axioms mixed
#print axioms registers
#print axioms final_pc
#print axioms ram_answers
#print axioms raw_ram
#print axioms log_answers
#print axioms raw_log
#print axioms tm_answers
#print axioms raw_tm
#print axioms no_store
#print axioms word_answers
#print axioms raw_word
end SatTimeSpace.Audit163

namespace SatTimeSpace.Audit163
open RAM

/-- The only remaining restriction when space has a unit charge. -/
theorem only_time {M : Model}
    (ok : ∀ P x b s, M.Answers P x b 0 s → ∀ y c T r, M.Answers P y c T r → c = b) :
    Sim M false true ↔ M.SimulatedByRAM := by
  rw [characterize]
  refine ⟨And.left, fun sim => ⟨sim, ?_⟩⟩
  intro P x b T s h z y c U r h'
  have zero : T = 0 := by simpa [bill] using z
  subst T
  exact ok P x b s h y c U r h'

theorem time_ram : Sim RAM false true ↔ RAM.SimulatedByRAM :=
  only_time (fun _ _ _ _ h _ _ _ _ => constant h)

theorem time_tm : Sim randomAccessTM false true ↔ randomAccessTM.SimulatedByRAM := by
  apply only_time
  intro P x b s h
  have absurd : Sum.inl P.start = (Sum.inr b : Fin P.states ⊕ Bool) := h.1
  cases absurd

theorem time_word : Sim wordRAM false true ↔ wordRAM.SimulatedByRAM := by
  apply only_time
  rintro ⟨P, k⟩ x b s h
  have absurd : ([] : List ℕ) = [b.toNat] := h.1.2
  cases absurd

theorem time_log : Sim logCostRAM false true ↔ logCostRAM.SimulatedByRAM := by
  apply only_time
  intro P x b s h y c T r h'
  change List Instruction at P
  obtain ⟨steps, final, cost, _⟩ := h
  have zero : steps = 0 := by
    have le : steps ≤ ∑ t ∈ Finset.range steps, logCost P x t := by
      calc
        _ = ∑ _t ∈ Finset.range steps, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun t _ => Nat.le_add_right _ _)
    exact Nat.eq_zero_of_le_zero (le.trans cost)
  subst steps
  obtain ⟨u, other, _, _⟩ := h'
  have first : P[0]? = some (.halt b) := final
  have same : run P y 0 u = run P y 0 0 := run_halted (by
    have z : P[(run P y 0 0).pc]? = some (.halt b) := first
    rw [z]
    rfl) (Nat.zero_le u)
  rw [same] at other
  change P[0]? = _ at other
  rw [first] at other
  exact (Instruction.halt.inj (Option.some.inj other)).symm

/-- A separate abstract, monotone model. Every nonempty input is answered
    using the first bit, even with a time budget of zero. -/
def freeRead : Model where
  Program := Unit
  Answers _ x b _ s := (∃ xs, x = b :: xs) ∧ 1 ≤ s

theorem freeRead_sim : freeRead.SimulatedByRAM := by
  refine ⟨1, fun _ => ⟨first, fun _ => 1, ⟨1, fun n => Nat.le_add_left _ _⟩, ?_⟩⟩
  rintro _ b T s ⟨⟨xs, rfl⟩, h⟩
  dsimp only
  apply RAM.answers_mono (ram_answers b xs)
  · simp only [pow_one, Nat.mul_one]
    exact le_trans (show 2 ≤ s+1 by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos T))
  · cases b <;> simp

theorem freeRead_time : ¬ Sim freeRead false true := by
  intro h
  have no : freeRead.Answers () [false] false 0 1 := ⟨⟨[], rfl⟩, le_rfl⟩
  have yes : freeRead.Answers () [true] true 0 1 := ⟨⟨[], rfl⟩, le_rfl⟩
  cases necessary h () _ _ _ _ no (.inl rfl) _ _ _ _ yes

#print axioms only_time
#print axioms time_ram
#print axioms time_tm
#print axioms time_word
#print axioms time_log
#print axioms freeRead_sim
#print axioms freeRead_time
end SatTimeSpace.Audit163
