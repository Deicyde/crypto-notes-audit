import GroupDiameter.Sign

/-!
For every odd permutation s distinct from its inverse, take all odd
permutations except s⁻¹ as generators. Every element has a positive
word of length at most three. For s⁻¹ this is sharp, even though the
single inverse letter would suffice in the undirected convention.
No walk probabilities or growth hypotheses are used here.
-/

namespace GroupDiameter.Audit.Odd
open Equiv
open scoped Pointwise
variable {n : ℕ} {s : Perm (Fin n)}

def steps (s : Perm (Fin n)) : Set (Perm (Fin n)) :=
  {g | sgn g = -1 ∧ g ≠ s⁻¹}

theorem present (odd : sgn s = -1) (diff : s⁻¹ ≠ s) : s ∈ steps s :=
  ⟨odd, Ne.symm diff⟩

theorem even_pair (odd : sgn s = -1) (diff : s⁻¹ ≠ s)
    (g : Perm (Fin n)) (even : sgn g = 1) (nontriv : g ≠ 1) :
    g ∈ steps s ^ 2 := by
  have other : s⁻¹ * g ∈ steps s := by
    constructor
    · rw [sgn_mul, sgn_inv, odd, even, mul_one]
    · intro eq
      apply nontriv
      calc
        g = s * (s⁻¹ * g) := (mul_inv_cancel_left s g).symm
        _ = 1 := by rw [eq, mul_inv_cancel]
  rw [pow_two]
  exact Set.mem_mul.mpr ⟨s, present odd diff, s⁻¹ * g, other, mul_inv_cancel_left s g⟩

theorem triple (odd : sgn s = -1) (diff : s⁻¹ ≠ s)
    (g : Perm (Fin n)) (negative : sgn g = -1) (different : g ≠ s) :
    g ∈ steps s ^ 3 := by
  have even : sgn (s⁻¹ * g) = 1 := by rw [sgn_mul, sgn_inv, odd, negative]; norm_num
  have nontriv : s⁻¹ * g ≠ 1 := by
    intro eq
    apply different
    calc
      g = s * (s⁻¹ * g) := (mul_inv_cancel_left s g).symm
      _ = s := by rw [eq, mul_one]
  have pair := even_pair odd diff _ even nontriv
  rw [pow_succ' (steps s) 2]
  exact Set.mem_mul.mpr ⟨s, present odd diff, s⁻¹ * g, pair, mul_inv_cancel_left s g⟩

theorem all_words (odd : sgn s = -1) (diff : s⁻¹ ≠ s) (g : Perm (Fin n)) :
    IsProductOfAtMost 3 (steps s) g := by
  by_cases even : g ∈ alternatingGroup (Fin n)
  · by_cases id : g = 1
    · subst g
      exact ⟨0, by norm_num, by simp⟩
    · exact ⟨2, by norm_num, even_pair odd diff g (sgn_of_even even) id⟩
  · by_cases eq : g = s
    · subst g
      exact ⟨1, by norm_num, by rw [pow_one]; exact present odd diff⟩
    · exact ⟨3, by norm_num, triple odd diff g (sgn_of_odd even) eq⟩

theorem inverse_not_two (odd : sgn s = -1) :
    ¬ IsProductOfAtMost 2 (steps s) s⁻¹ := by
  have neg : sgn s⁻¹ = -1 := by rw [sgn_inv, odd]
  rintro ⟨k, le, mem⟩
  have small : k ≤ 2 := by exact_mod_cast le
  interval_cases k
  · rw [pow_zero] at mem
    have eq : s⁻¹ = 1 := mem
    rw [eq] at neg
    have pos : sgn (1 : Perm (Fin n)) = 1 := sgn_of_even (Subgroup.one_mem _)
    linarith
  · rw [pow_one] at mem
    exact mem.2 rfl
  · rw [pow_two] at mem
    obtain ⟨a, ha, b, hb, eq⟩ := Set.mem_mul.mp mem
    rw [← eq, sgn_mul, ha.1, hb.1] at neg
    norm_num at neg

theorem generates (odd : sgn s = -1) (diff : s⁻¹ ≠ s) :
    Subgroup.closure (steps s) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨k, _, mem⟩ := all_words odd diff g
  exact Subgroup.pow_subset Subgroup.subset_closure mem

/-- The four-cycle (0 1 2 3), fixing every other point. -/
theorem cycle (large : 4 ≤ n) : ∃ s : Perm (Fin n), sgn s = -1 ∧ s⁻¹ ≠ s := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let d : Fin n := ⟨3, by omega⟩
  have ab : a ≠ b := by simp [a, b]
  have ac : a ≠ c := by simp [a, c]
  have ad : a ≠ d := by simp [a, d]
  have bc : b ≠ c := by simp [b, c]
  have bd : b ≠ d := by simp [b, d]
  have cd : c ≠ d := by simp [c, d]
  let s := swap a b * swap b c * swap c d
  have first : s a = b := by
    simp [s, Perm.mul_apply, swap_apply_def, ab, ac, ad]
  have second : s b = c := by
    simp [s, Perm.mul_apply, swap_apply_def, bc, bd, Ne.symm ac, Ne.symm bc]
  have transposition (i j : Fin n) (ne : i ≠ j) : sgn (swap i j) = -1 := by
    rw [sgn, Perm.sign_swap ne]
    simp
  refine ⟨s, ?_, ?_⟩
  · rw [show s = swap a b * swap b c * swap c d from rfl, sgn_mul, sgn_mul,
      transposition a b ab, transposition b c bc, transposition c d cd]
    norm_num
  · intro eq
    have sq : s * s = 1 := by
      calc
        s * s = s⁻¹ * s := congrArg (fun p : Perm (Fin n) => p * s) eq.symm
        _ = 1 := inv_mul_cancel s
    have fixed := DFunLike.congr_fun sq a
    change s (s a) = a at fixed
    rw [first, second] at fixed
    exact ac fixed.symm

theorem sharp (large : 4 ≤ n) :
    ∃ s : Perm (Fin n), s ∈ steps s ∧ Subgroup.closure (steps s) = ⊤ ∧
      (∀ g, IsProductOfAtMost 3 (steps s) g) ∧
      s⁻¹ ∈ steps s ^ 3 ∧ ¬ IsProductOfAtMost 2 (steps s) s⁻¹ := by
  obtain ⟨s, odd, diff⟩ := cycle large
  exact ⟨s, present odd diff, generates odd diff, all_words odd diff,
    triple odd diff s⁻¹ (by rw [sgn_inv, odd]) diff, inverse_not_two odd⟩

#print axioms all_words
#print axioms inverse_not_two
#print axioms generates
#print axioms cycle
#print axioms sharp
end GroupDiameter.Audit.Odd
