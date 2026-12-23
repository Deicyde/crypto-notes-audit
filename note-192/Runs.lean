import Std

/- A word test with two copies of the same run and one fresh variable.
   All lengths and exponents are natural numbers, including zero. -/
namespace TwoRuns
variable {α : Type} {a b : α}

def test (a b : α) (r : Nat) (X : List α) : Prop :=
  X ++ b :: List.replicate r a = List.replicate r a ++ b :: X

theorem divisibility (ab : a ≠ b) (r : Nat) (X : List α)
    (h : test a b r X) : r+1 ∣ X.length+1 := by
  by_cases small : X.length < r
  · have short : X.length < (List.replicate r a).length := by simpa using small
    unfold test at h
    have eq := congrArg (fun w : List α => w[X.length]?) h
    simp [List.getElem?_append_left short, small] at eq
    exact False.elim (ab eq.symm)
  by_cases same : X.length = r
  · rw [same]
    exact Nat.dvd_refl _
  let P := List.replicate r a ++ [b]
  have len : P.length = r+1 := by simp [P]
  have le : P.length ≤ X.length := by omega
  have eq : X ++ b :: List.replicate r a = P ++ X := by
    simpa [P,test] using h
  have lead := congrArg (List.take P.length) eq
  rw [List.take_append_of_le_length le, List.take_left] at lead
  let Y := X.drop P.length
  have split : X = P ++ Y := by
    simpa only [lead] using (List.take_append_drop P.length X).symm
  have rest : test a b r Y := by
    rw [split, List.append_assoc] at eq
    simpa [P,test] using (List.append_cancel_left eq)
  have less : Y.length < X.length := by simp [Y,len]; omega
  have ih := divisibility ab r Y rest
  have sz : X.length+1 = (r+1) + (Y.length+1) := by
    have hx := congrArg List.length split
    rw [List.length_append,len] at hx
    omega
  rw [sz]
  exact Nat.dvd_add (Nat.dvd_refl _) ih
termination_by X.length

theorem test_iff (ab : a ≠ b) (r k : Nat) :
    (∃ X : List α, X.length = k ∧ test a b r X) ↔ r+1 ∣ k+1 := by
  constructor
  · rintro ⟨X, rfl, h⟩
    exact divisibility ab r X h
  · rintro ⟨t, ht⟩
    cases t with
    | zero => simp at ht
    | succ t =>
      induction t generalizing k with
      | zero =>
        have hk : k = r := by simpa using ht
        exact ⟨List.replicate r a, by simp [hk], rfl⟩
      | succ t ih =>
        rw [Nat.mul_succ] at ht
        have hp : 0 < (r+1)*(t+1) := Nat.mul_pos (by omega) (by omega)
        have hk : (k - (r+1)) + 1 = (r+1) * (t+1) := by
          omega
        obtain ⟨Y, size, hY⟩ := ih _ hk
        refine ⟨List.replicate r a ++ b :: Y, ?_, ?_⟩
        · simp [size]; omega
        · unfold test at hY ⊢
          simp [List.append_assoc, hY]

/-- Appending the suffix forces the old equation too, even if its two
    substituted sides were not known to have the same length. -/
theorem append_iff (a b : α) (r : Nat) (X L R : List α) :
    L ++ b :: (X ++ b :: List.replicate r a) =
      R ++ b :: (List.replicate r a ++ b :: X) ↔
    L = R ∧ test a b r X := by
  constructor
  · intro h
    have sizes := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_replicate] at sizes
    have len : L.length = R.length := by omega
    obtain ⟨same, eq⟩ := List.append_inj h len
    exact ⟨same, (List.cons.inj eq).2⟩
  · rintro ⟨rfl,h⟩
    unfold test at h
    rw [h]

#print axioms divisibility
#print axioms test_iff
#print axioms append_iff
end TwoRuns
