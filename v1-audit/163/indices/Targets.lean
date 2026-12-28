/-! The source pair, the exact acceptance test for the correct answer, and exclusion
of both labels when the declared number of variables exceeds the number of clauses. -/
namespace SatTimeSpace.Audit
open ProofSystems (CNF)

variable {la a : ℕ} {F : Bool → ℕ → Clause} {b : Bool}

def source (la : ℕ) (F : Bool → ℕ → Clause) : List Bool :=
  fixedWidth la (listClauses la (F true)) ++ fixedWidth la (listClauses la (F false))

theorem promised (h : PairInstance la F b) : xSAT₀ (source la F) b :=
  ⟨la, _, _, isFixedSize_listClauses (h.below true), isFixedSize_listClauses (h.below false),
    rfl, (h.answer_iff true).trans (satisfiable_listClauses ..),
    (h.answer_iff false).trans (satisfiable_listClauses ..)⟩

def output (a la : ℕ) (F : Bool → ℕ → Clause) (s : Bool) : List Bool :=
  dimacs.write (printed a (2^la) (F s))

theorem outside (tooHigh : 13 * 2^la < a + 1) (F : Bool → ℕ → Clause) (answer : Bool) :
    ¬ ThreeSAT dimacs (output a la F true) answer ∧
    ¬ xSAT dimacs (output a la F true ++ output a la F false) answer := by
  have impossible : ¬ numVariables (printed a (2^la) (F true)) ≤
      (printed a (2^la) (F true)).length := by
    obtain ⟨v, c⟩ := counts (a := a) (φ := F true) (Nat.two_pow_pos la)
    omega
  constructor
  · rintro ⟨ψ, valid, text, _⟩
    exact impossible (necessary (congrArg (fun l => l ++ ([] : List Bool)) text) valid)
  · rintro ⟨ψ, χ, valid, _, text, _, _⟩
    change dimacs.write (printed a (2^la) (F true)) ++ output a la F false =
      dimacs.write ψ ++ [] ++ dimacs.write χ at text
    rw [List.append_nil] at text
    exact impossible (necessary text valid)

theorem targets (a : ℕ) (h : PairInstance la F b) :
    SAT dimacs (output a la F true) b ∧
    (ThreeSAT dimacs (output a la F true) b ↔ a + 1 ≤ 13 * 2^la) ∧
    (xSAT dimacs (output a la F true ++ output a la F false) b ↔ a + 1 ≤ 13 * 2^la) := by
  have ok : ∀ s, b = s ↔ (printed a (2^la) (F s)).Satisfiable :=
    fun s => (h.answer_iff s).trans (equivalent (h.below s)).symm
  refine ⟨⟨_, rfl, ok true⟩, ?_, ?_⟩
  · exact ⟨fun mem => le_of_not_gt fun high => (outside high F b).1 mem,
      fun bound => ⟨_, (admissible (Nat.two_pow_pos la)).2 bound, rfl, ok true⟩⟩
  · constructor
    · exact fun mem => le_of_not_gt fun high => (outside high F b).2 mem
    · intro bound
      refine ⟨_, _, (admissible (Nat.two_pow_pos la)).2 bound,
        (admissible (Nat.two_pow_pos la)).2 bound, ?_, ok true, ok false⟩
      change _ = _ ++ ([] : List Bool) ++ _
      rw [List.append_nil]
      rfl

def repeated (s : Bool) : Clause := ((s, 0), (s, 0), (s, 0))

def examplePair (b s : Bool) (k : ℕ) : Clause :=
  repeated (if s = b ∨ k = 0 then true else false)

theorem nonempty (h : 0 < la) (b : Bool) : PairInstance la (examplePair b) b := by
  have h1 : 1 < 2^la := lt_of_le_of_lt h la.lt_two_pow_self
  constructor
  · intro s k
    exact ⟨Nat.two_pow_pos la, Nat.two_pow_pos la, Nat.two_pow_pos la⟩
  · exact ⟨fun _ => true, fun k _ => Or.inl (by simp [examplePair, repeated])⟩
  · rintro ⟨v, good⟩
    have z := good 0 (Nat.two_pow_pos la)
    have o := good 1 h1
    cases b <;> simp [Clause.Holds, examplePair, repeated] at z o <;> simp_all

theorem smallest (b : Bool) :
    let F := examplePair b
    xSAT₀ (source 1 F) b ∧ SAT dimacs (output 99 1 F true) b ∧
    (∀ ans, ¬ ThreeSAT dimacs (output 99 1 F true) ans ∧
      ¬ xSAT dimacs (output 99 1 F true ++ output 99 1 F false) ans) ∧
    ThreeSAT dimacs (output 9 1 F true) b ∧
    xSAT dimacs (output 9 1 F true ++ output 9 1 F false) b := by
  have h := nonempty (la := 1) (by decide) b
  exact ⟨promised h, (targets 99 h).1, outside (by decide) (examplePair b),
    (targets 9 h).2.1.mpr (by decide), (targets 9 h).2.2.mpr (by decide)⟩

end SatTimeSpace.Audit
