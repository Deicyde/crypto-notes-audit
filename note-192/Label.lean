import WordEquations.Reduction

/- A single monomial already leaves a very large name in the output.
   Parameters M are arbitrary, except in the last theorem. -/
namespace LabelAudit
open WordEquations Encodable
variable {α : Type}

def zeros (e : ℕ) : List (Fin 1) := List.replicate e 0
def index (e : ℕ) := encode (zeros e)
def label (e : ℕ) := 1 + 2 * index e
def checkForm (e : ℕ) : AffineForm ℕ := ⟨[(1, label e)], 0⟩
noncomputable def poly (e : ℕ) : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0 ^ e

theorem index_step (e : ℕ) : index (e+1) = index e * index e + 1 := by
  change Nat.pair 0 (index e) + 1 = _
  unfold Nat.pair
  split <;> simp_all <;> omega

theorem large_index (k : ℕ) : 2 ^ (2 ^ k) ≤ index (k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, index_step, pow_succ (2 : ℕ) k,
      pow_mul, sq]
    exact (Nat.mul_le_mul ih ih).trans (Nat.le_succ _)

theorem large_label (k : ℕ) : 2 ^ (2 ^ k + 1) < label (k+2) := by
  rw [label, pow_succ]
  have := large_index k
  omega

theorem one_term (e : ℕ) : termsOf (poly e) = {(1, [e])} := by
  simp [poly, termsOf, MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial,
    MvPolynomial.coeff_monomial, List.ofFn_succ]

theorem monomial_list (e : ℕ) :
    formInMonomials 1 (termsOf (poly e)) = ⟨[(1, zeros e)], 0⟩ := by
  simp [formInMonomials, one_term, Complexity.sorted, List.finRange_succ, zeros]

theorem constraint_occurs (M : Gadget α (Fin 3)) (e : ℕ) :
    checkForm e ∈ (reduction M 1 (termsOf (poly e))).constraints := by
  unfold reduction
  rw [monomial_list]
  simp only [polynomialGadget, ConstrainedEquation.pad, Gadget.toEquation, Gadget.project,
    Gadget.and, Gadget.linear, Gadget.copy, List.map_append, List.map_cons, List.map_nil,
    List.mem_append, List.mem_singleton]
  exact .inr (.inr rfl)

theorem label_occurs [Nonempty α] {M : Gadget α (Fin 3)}
    (h : M.Defines fun ξ => ξ 2 = ξ 0 * ξ 1) (e : ℕ) :
    let I := reduction M 1 (termsOf (poly e))
    I.IsStrictlyRegular ∧ label e ∈ I.equation.variables := by
  have strict := (reduction_correct h (poly e)).1
  exact ⟨strict, strict.2 _ (constraint_occurs M e) (1, label e) List.mem_cons_self⟩

#print axioms large_label
#print axioms constraint_occurs
#print axioms label_occurs
end LabelAudit
