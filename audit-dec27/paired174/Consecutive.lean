import WordLength
import Prefix

/-! Keep the original unary bit clock and restrict to inputs using every
integer name between zero and the largest variable. Even these pairs
require at least a quadratic number of steps in the literal count. -/

namespace Audit174.Prefix
open ProofSystems Complexity

theorem cost_identity (F : CNF ℕ) : codeLength F = Pair.unaryBits F := by
  have price : (fun l : Pair.Literal => codeLength l + 1) =
      (fun l : Pair.Literal => 2*l.1 + if l.2 then 6 else 4) := by
    funext l
    rcases l with ⟨n,b⟩
    have pair : codeLength (n,b) = codeLength n + codeLength b + 1 :=
      congrArg (·+1) List.length_append
    rw [pair,codeLength_eq n,size_enc_nat]
    cases b
    · change 2 * n + 1 + 1 + 1 + 1 = 2 * n + 4
      omega
    · change 2 * n + 1 + 3 + 1 + 1 = 2 * n + 6
      omega
  rw [Transfer.formula_bits,price]
  rfl

theorem unbroken_names (m i : ℕ) :
    ((∃ l ∈ (satInput 0 m).flatten, l.1 = i) ↔ i < 6 + 3*m) ∧
    ((∃ l ∈ (unsatInput 0 m).flatten, l.1 = i) ↔ i < 6 + 3*m) :=
  ⟨Pair.consecutive m i,Pair.same_names m i⟩

theorem tape_exact (k m : ℕ) :
    codeLength (satInput k m) = 229 + 9*m*m + (53+6*k)*m ∧
    codeLength (unsatInput k m) = 229 + 9*m*m + (53+6*k)*m := by
  rw [cost_identity,cost_identity]
  exact Pair.exact_bits k m

theorem quadratic {reduce : CNF ℕ → CNF ℕ} {C : ℝ} (spec : Transfer.Branches reduce C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (M : TuringMachine) (t u : ℕ),
      M.Outputs (encode (satInput 0 m)) (encode (reduce (satInput 0 m))) t →
      M.Outputs (encode (unsatInput 0 m)) (encode (reduce (unsatInput 0 m))) u →
      (satInput 0 m).size ^ 2 ≤ 4*t ∧ (unsatInput 0 m).size ^ 2 ≤ 4*u := by
  obtain ⟨K,reads⟩ := lower_bound spec
  refine ⟨K+1,fun m hm M t u yes no => ?_⟩
  obtain ⟨_,first,second,_,_⟩ := reads 0 m (by omega) M t u yes no
  rw [(tape_exact 0 m).1] at first second
  rw [(literal_counts 0 m).1,(literal_counts 0 m).2]
  have one : 1 ≤ m := by omega
  have cost : (3*m+27)^2 ≤ 4*(180+9*m*m+53*m) := by nlinarith [Nat.zero_le (m*m)]
  constructor
  · exact cost.trans (Nat.mul_le_mul_left 4 (by omega))
  · exact cost.trans (Nat.mul_le_mul_left 4 (by omega))

#print axioms cost_identity
#print axioms unbroken_names
#print axioms tape_exact
#print axioms quadratic

end Audit174.Prefix
