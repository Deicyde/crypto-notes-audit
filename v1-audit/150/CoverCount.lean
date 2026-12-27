import Std

/-! Count only actual gates in an exact signed cover. An assignment list
can contain repetitions. The CNF and restriction arguments enter via the
two inequalities in signedCover. -/
namespace CoverCount
variable {X : Type} {B : Nat}

private theorem splitCount (T A : X → Bool) (xs : List X) :
    xs.countP T ≤ xs.countP A + xs.countP (fun x => T x && !A x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases T x <;> cases A x <;> simp <;> omega

private theorem unionCount (xs : List X) (gates : List (X → Bool))
    (hit : (X → Bool) → X → Bool)
    (small : ∀ w ∈ gates, (2*B) * xs.countP (hit w) ≤ xs.length)
    (T : X → Bool) (cover : ∀ x ∈ xs, T x = true → ∃ w ∈ gates, hit w x = true) :
    (2*B) * xs.countP T ≤ gates.length * xs.length := by
  induction gates generalizing T with
  | nil =>
    have e : xs.countP T = xs.countP (fun _ => false) :=
      List.countP_congr fun x hx => by simp [show T x = false by
        cases h : T x
        · rfl
        · simpa using cover x hx h]
    simp [e]
  | cons w ws ih =>
    have rest := ih (fun u hu => small u (by simp [hu])) (fun x => T x && !hit w x)
      (by
        intro x hx h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨u,hu,ok⟩ := cover x hx h.1
        rcases List.mem_cons.mp hu with rfl|mem
        · simp [ok] at h
        · exact ⟨u,mem,ok⟩)
    have left := small w (by simp)
    have cut := Nat.mul_le_mul_left (2*B) (splitCount T (hit w) xs)
    rw [Nat.mul_add] at cut
    rw [List.length_cons, Nat.succ_mul ws.length xs.length]
    omega

/-- A designated side T of the output has bias at most 1/(2B) against it.
For each wire and sign allowed in the cover, all matches are in T and
their mass is at most 1/(2B). An opposite output rules out using both
signs of a single gate. -/
theorem signedCover (xs : List X) (gates : List (X → Bool))
    (T : X → Bool) (useSign : (X → Bool) → Bool → Bool)
    (positive : 0 < xs.length) (other : ∃ y, T y = false)
    (balance : (2*B) * xs.length ≤ 2 * ((2*B) * xs.countP T) + xs.length)
    (sound : ∀ w ∈ gates, ∀ x, useSign w (w x) = true → T x = true)
    (small : ∀ w ∈ gates, ∀ b, useSign w b = true →
      (2*B) * xs.countP (fun x => w x == b) ≤ xs.length)
    (cover : ∀ x ∈ xs, T x = true → ∃ w ∈ gates, useSign w (w x) = true) :
    B ≤ gates.length := by
  obtain ⟨y,hy⟩ := other
  have total := unionCount (B := B) xs gates (fun w x => useSign w (w x)) (by
    intro w hw
    have off : useSign w (w y) = false := by
      cases e : useSign w (w y)
      · rfl
      · have := sound w hw y e
        simp [hy] at this
    cases e : useSign w (!w y) with
    | false =>
      have eq : xs.countP (fun x => useSign w (w x)) = xs.countP (fun _ => false) :=
        List.countP_congr fun x _ => by
          cases eq : w y <;> cases w x <;> simp_all only [Bool.not_true, Bool.not_false,
            Bool.false_eq_true, iff_self]
      simp [eq]
    | true =>
      have eq : xs.countP (fun x => useSign w (w x)) = xs.countP (fun x => w x == !w y) :=
        List.countP_congr fun x _ => by
          cases eq : w y <;> cases w x <;> simp [eq] at off e ⊢ <;> simp [off,e]
      rw [eq]
      exact small w hw _ e) T cover
  apply Nat.le_of_not_gt
  intro lt
  have gap := Nat.mul_le_mul_right xs.length (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at gap
  rw [Nat.mul_assoc 2 B xs.length] at balance
  omega

#print axioms signedCover
end CoverCount
