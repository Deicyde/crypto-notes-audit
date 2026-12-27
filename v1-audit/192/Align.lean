import Std

/-!
A control for the two consecutive word equations in divisibilitySystem.
The pair is deliberately checked *without* its two alignment constraints.
-/
namespace Align
variable {α : Type}

def copies (W : List α) : Nat → List α
  | 0 => []
  | n + 1 => W ++ copies W n

theorem copies_len (W : List α) (n : Nat) :
    (copies W n).length = W.length * n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.mul_succ, Nat.add_comm]

theorem commute (W : List α) (n : Nat) :
    W ++ copies W n = copies W n ++ W := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, List.append_assoc W (copies W n) W]
    exact congrArg (W ++ ·) ih

theorem run (a : α) (n : Nat) :
    List.replicate n a ++ [a] = a :: List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, ih]

theorem pair (a b : α) (t q : Nat) (ht : 0 < t) :
    let U := t + 2
    let V := U * q + t
    ¬ U ∣ V ∧ ∃ X Y Z₁ Z₂ : List α,
      X.length = U - 1 ∧ Z₁.length = V ∧ Z₂.length = V ∧
      (a :: X ++ Z₁) ++ (Z₂ ++ b :: Y) = (Z₁ ++ a :: Y) ++ (b :: X ++ Z₂) ∧
      (a :: X ++ Z₁).length ≠ (Z₁ ++ a :: Y).length ∧
      (Z₂ ++ b :: Y).length ≠ (b :: X ++ Z₂).length := by
  intro U V
  have wrong : ¬ U ∣ V := by
    intro h
    have bad : U ∣ t := (Nat.dvd_add_iff_right (Nat.dvd_mul_right U q)).mpr h
    have := Nat.le_of_dvd ht bad
    omega
  let A := List.replicate t a
  let X := A ++ [b]
  let W := a :: X
  let C := copies W q
  let B := List.replicate V b
  have xLen : X.length = U - 1 := by simp [X, A, U]
  have zLen : (C ++ A).length = V := by simp [C, copies_len, W, X, A, V, U]
  refine ⟨wrong, X, [], C ++ A, B, xLen, zLen, by simp [B], ?_, ?_, ?_⟩
  · change (W ++ (C ++ A)) ++ (B ++ [b]) = ((C ++ A) ++ [a]) ++ (b :: X ++ B)
    rw [← List.append_assoc W, commute W q, List.append_assoc C A, run a t, run b V]
    simp [C, W, X, A, B]
  · simp [X, A]
    omega
  · simp [X, A]
    omega

/-- The four simultaneous tests at the wrong value v = u² - 2. -/
theorem shifted (a b : α) (u : Nat) (hu : 3 ≤ u) (j : Nat) :
    let U := u + j
    let V := u^2 - 2 + j*u
    ¬ U ∣ V ∧ ∃ X Y Z₁ Z₂ : List α,
      X.length = U - 1 ∧ Z₁.length = V ∧ Z₂.length = V ∧
      (a :: X ++ Z₁) ++ (Z₂ ++ b :: Y) = (Z₁ ++ a :: Y) ++ (b :: X ++ Z₂) ∧
      (a :: X ++ Z₁).length ≠ (Z₁ ++ a :: Y).length ∧
      (Z₂ ++ b :: Y).length ≠ (b :: X ++ Z₂).length := by
  have p : 0 < u+j-2 := by omega
  have witness := pair a b (u+j-2) (u-1) p
  dsimp only at witness ⊢
  have e₁ : u+j-2+2 = u+j := by omega
  have e₂ : (u+j)*(u-1) + (u+j-2) = u^2-2+j*u := by
    have bound : u ≤ u*u := Nat.le_mul_of_pos_left _ (by omega)
    have bound' : u+j ≤ (u+j)*u := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.pow_two]
    rw [Nat.add_mul] at bound'
    omega
  rw [e₁, e₂] at witness
  exact witness

/-- Keeping even one of the two length equalities forces the split. -/
theorem aligned {L₁ L₂ R₁ R₂ : List α} (eq : L₁ ++ L₂ = R₁ ++ R₂)
    (len : L₁.length = R₁.length ∨ L₂.length = R₂.length) :
    L₁ = R₁ ∧ L₂ = R₂ := by
  have h := congrArg List.length eq
  simp only [List.length_append] at h
  exact List.append_inj eq (by omega)

#print axioms pair
#print axioms shifted
#print axioms aligned
end Align
