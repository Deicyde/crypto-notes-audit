namespace SatTimeSpace
namespace Audit163
open Shared RAM

/-- Constant scaling for exactly the polylog predicate in the library. -/
theorem scale (d : ℕ) (p : ℕ → ℕ) (hp : PolylogBounded p) :
    PolylogBounded (fun n => d * p n) := by
  obtain ⟨c, h⟩ := hp
  refine ⟨c + d + d * (1 + c), fun n => ?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left d (h n))
  by_cases small : Nat.log 2 n ≤ 1
  · have a := Nat.pow_le_pow_left small c
    rw [one_pow] at a
    exact le_trans (Nat.mul_le_mul_left d (Nat.add_le_add_right a c)) (by omega)
  · rw [Nat.mul_add]
    have a : d ≤ (Nat.log 2 n) ^ d :=
      Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega) d)
    apply Nat.add_le_add
    · rw [Nat.mul_comm]
      apply le_trans (Nat.mul_le_mul_left _ a)
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · rw [Nat.mul_add, Nat.mul_one]
      omega

def bill (pad : Bool) (n : ℕ) := if pad then max n 1 else n

/-- The two switches control a minimum charge of one independently. -/
def Sim (M : Model) (time space : Bool) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ P, ∃ Q p, PolylogBounded p ∧ ∀ x b T s, M.Answers P x b T s →
    let H := (bill space s)^k * p x.length
    RAM.Answers Q x b (bill time T * H) H

theorem normalized (M : Model) : M.SimulatedByRAM ↔ Sim M true true :=
  Unit163.equiv M.Answers RAM.Answers PolylogBounded scale
    (fun _ _ _ _ _ _ _ => RAM.answers_mono)

/-- A zero-time answer fixes the program's answer on every input. -/
theorem constant {P : List Instruction} {x y : List Bool} {b c : Bool} {s T u : ℕ}
    (atZero : RAM.Answers P x b 0 s) (other : RAM.Answers P y c T u) : c = b := by
  have first : P[0]? = some (.halt b) := atZero.1
  have always : ∀ n, run P y 0 n = Config.initial 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [run, ih]; simp only [Config.initial, first, Instruction.exec]
  have final : P[(run P y 0 T).pc]? = some (.halt c) := other.1
  rw [always] at final
  change P[0]? = _ at final
  rw [first] at final
  exact (Instruction.halt.inj (Option.some.inj final)).symm

theorem halt (x : List Bool) (b : Bool) (T s : ℕ) : RAM.Answers [.halt b] x b T s := by
  apply RAM.answers_mono (T := 0) (s := 0) _ (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨rfl, fun t ht => ?_⟩
  have eq : t = 0 := by omega
  subst t
  simp [run, Config.InSpace, Config.initial]

/-- One zero factor forces agreement across all answering runs of that program,
even runs on other inputs of different lengths with both costs positive. -/
def Restriction (M : Model) (time space : Bool) : Prop :=
  ∀ P x b T s, M.Answers P x b T s → (bill time T = 0 ∨ bill space s = 0) →
    ∀ y c U r, M.Answers P y c U r → c = b

theorem necessary {M : Model} {t s : Bool} (sim : Sim M t s) : Restriction M t s := by
  obtain ⟨k, hk, h⟩ := sim
  intro P x b T S h₁ z y c U r h₂
  obtain ⟨Q, p, _, runs⟩ := h P
  have e : bill t T * (bill s S ^ k * p x.length) = 0 := by
    rcases z with z | z
    · rw [z, Nat.zero_mul]
    · rw [z, Nat.zero_pow hk, Nat.zero_mul, Nat.mul_zero]
  have start := runs x b T S h₁
  dsimp only at start
  rw [e] at start
  exact constant start (runs y c U r h₂)

theorem characterize (M : Model) (t s : Bool) :
    Sim M t s ↔ M.SimulatedByRAM ∧ Restriction M t s := by
  constructor
  · intro sim
    refine ⟨(normalized M).mpr ?_, necessary sim⟩
    obtain ⟨k, hk, h⟩ := sim
    refine ⟨k, hk, fun P => ?_⟩
    obtain ⟨Q, p, hp, runs⟩ := h P
    refine ⟨Q, p, hp, fun x b T S h₁ => ?_⟩
    have inc (a : Bool) (n : ℕ) : bill a n ≤ bill true n := by
      cases a <;> simp [bill]
    have big := Nat.mul_le_mul_right (p x.length) (Nat.pow_le_pow_left (inc s S) k)
    exact RAM.answers_mono (runs x b T S h₁) (Nat.mul_le_mul (inc t T) big) big
  · rintro ⟨sim, ok⟩
    obtain ⟨k, hk, h⟩ := (normalized M).mp sim
    refine ⟨k, hk, fun P => ?_⟩
    obtain ⟨Q, p, hp, runs⟩ := h P
    by_cases z : ∃ x b T S, M.Answers P x b T S ∧ (bill t T = 0 ∨ bill s S = 0)
    · obtain ⟨x, b, T, S, ans, zero⟩ := z
      refine ⟨[.halt b], p, hp, fun y c U r h₂ => ?_⟩
      rw [ok P x b T S ans zero y c U r h₂]
      exact halt _ _ _ _
    · refine ⟨Q, p, hp, fun x b T S h₁ => ?_⟩
      have nz : ¬ (bill t T = 0 ∨ bill s S = 0) := fun e => z ⟨x,b,T,S,h₁,e⟩
      have eq (a : Bool) (n : ℕ) (hne : bill a n ≠ 0) : bill a n = bill true n := by
        cases a
        · change n ≠ 0 at hne
          exact (max_eq_left (show 1 ≤ n by omega)).symm
        · rfl
      dsimp only
      rw [eq t T (fun e => nz (.inl e)), eq s S (fun e => nz (.inr e))]
      exact runs x b T S h₁

#print axioms scale
#print axioms normalized
#print axioms constant
#print axioms halt
#print axioms necessary
#print axioms characterize
end Audit163
end SatTimeSpace
