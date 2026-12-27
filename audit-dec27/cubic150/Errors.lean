import Std

/-!
Finite parts of the Note 150 error check. Repetitions in a list represent
weights. The restriction law, switching, and the conversion to a CNF
cover are external mathematical inputs.
-/

namespace CubicErrors

variable {X : Type}

/-- If every sample fails, charge a whole unit to a bad event or to its cost. -/
private theorem charge (xs : List X) (N : Nat) (a g s : X → Bool) (cost : X → Nat)
    (miss : ∀ x ∈ xs, a x = false → g x = false → s x = false → N < cost x) :
    N * xs.length ≤ N * xs.countP a + N * xs.countP g + N * xs.countP s +
      (xs.map cost).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rest := ih (fun y h => miss y (List.mem_cons_of_mem _ h))
    have step := miss x (by simp)
    cases ha : a x <;> cases hg : g x <;> cases hs : s x <;>
      simp [ha, hg, hs, Nat.mul_add] at step ⊢ <;> omega

/-- Take cost to be 2B times the number of errors on an N-point cube.
A global error rate at most 1/(4B) gives the displayed average bound. -/
theorem goodSample (xs : List X) (N : Nat) (a g s : X → Bool) (cost : X → Nat)
    (len : 0 < xs.length) (pos : 0 < N)
    (coeff : 8 * xs.countP a ≤ xs.length)
    (groups : 8 * xs.countP g ≤ xs.length)
    (switching : 16 * xs.countP s ≤ xs.length)
    (average : 2 * (xs.map cost).sum ≤ N * xs.length) :
    ∃ x ∈ xs, a x = false ∧ g x = false ∧ s x = false ∧ cost x ≤ N := by
  apply Classical.byContradiction
  intro no
  have total := charge xs N a g s cost (fun x hx ha hg hs =>
    Nat.lt_of_not_ge fun le => no ⟨x, hx, ha, hg, hs, le⟩)
  have scale (c k : Nat) (h : k * c ≤ xs.length) : k * (N * c) ≤ N * xs.length := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left N h
  have := Nat.mul_pos pos len
  have ca := scale _ _ coeff
  have cg := scale _ _ groups
  have cs := scale _ _ switching
  omega

private theorem monoCount (xs : List X) (P Q : X → Bool)
    (sub : ∀ x ∈ xs, P x = true → Q x = true) : xs.countP P ≤ xs.countP Q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rest := ih (fun y h => sub y (List.mem_cons_of_mem _ h))
    have step := sub x (by simp)
    cases hp : P x <;> cases hq : Q x <;> simp [hp, hq] at step ⊢ <;> omega

/-- On E, the predictor U is true. The signed imbalance for the target T
is the size of E minus twice the number of false positives. -/
theorem eventBound (xs : List X) (B : Nat) (T U E : X → Bool)
    (errors : (2*B) * xs.countP (fun x => T x != U x) ≤ xs.length)
    (implies : ∀ x ∈ xs, E x = true → U x = true)
    (corr : (2*B) * xs.countP E ≤ xs.length +
      2 * ((2*B) * xs.countP (fun x => E x && !T x))) :
    (2*B) * xs.countP E ≤ 3 * xs.length := by
  have sub := monoCount xs (fun x => E x && !T x) (fun x => T x != U x) (by
    intro x hx h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [h.2, implies x hx h.1])
  have := Nat.mul_le_mul_left (2*B) sub
  omega

/-- A surviving literal or a true constant has too much mass. -/
theorem noLiteral (B N c : Nat) (large : 16 ≤ B) (pos : 0 < N)
    (small : (2*B) * c ≤ 3*N) : 2*c < N := by
  have := Nat.mul_le_mul_right c large
  rw [Nat.mul_assoc] at small
  omega

private theorem splitCount (xs : List X) (P Q : X → Bool) :
    xs.countP P ≤ xs.countP Q + xs.countP (fun x => P x && !Q x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : P x <;> cases hq : Q x <;> simp [hp, hq] <;> omega

private theorem coverCount (xs : List X) (B : Nat) (U : X → Bool) (events : List (X → Bool))
    (small : ∀ E ∈ events, (2*B) * xs.countP E ≤ 3 * xs.length)
    (cover : ∀ x ∈ xs, U x = true → ∃ E ∈ events, E x = true) :
    (2*B) * xs.countP U ≤ events.length * (3 * xs.length) := by
  induction events generalizing U with
  | nil =>
    have eq : xs.countP U = xs.countP (fun _ => false) :=
      List.countP_congr fun x hx => by
        cases h : U x
        · rfl
        · simpa using cover x hx h
    simp [eq]
  | cons E es ih =>
    have rest := ih (fun x => U x && !E x) (fun F h => small F (List.mem_cons_of_mem _ h)) (by
      intro x hx h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨F, hF, hit⟩ := cover x hx h.1
      rcases List.mem_cons.mp hF with rfl | mem
      · simp [hit] at h
      · exact ⟨F, mem, hit⟩)
    have first := small E (by simp)
    have cut := Nat.mul_le_mul_left (2*B) (splitCount xs U E)
    rw [Nat.mul_add] at cut
    rw [List.length_cons, Nat.succ_mul es.length (3 * xs.length)]
    omega

/-- Even counting both signs separately, the number of covering events
must exceed B/4. With at most two events per gate this excludes B/8 gates. -/
theorem manyEvents (xs : List X) (B : Nat) (T U : X → Bool) (events : List (X → Bool))
    (large : 16 ≤ B) (pos : 0 < xs.length)
    (balance : (2*B) * xs.length ≤ 2 * ((2*B) * xs.countP T) + xs.length)
    (errors : (2*B) * xs.countP (fun x => T x != U x) ≤ xs.length)
    (implies : ∀ E ∈ events, ∀ x ∈ xs, E x = true → U x = true)
    (corr : ∀ E ∈ events, (2*B) * xs.countP E ≤ xs.length +
      2 * ((2*B) * xs.countP (fun x => E x && !T x)))
    (cover : ∀ x ∈ xs, U x = true → ∃ E ∈ events, E x = true) :
    B < 4 * events.length := by
  have total := coverCount xs B U events
    (fun E h => eventBound xs B T U E errors (implies E h) (corr E h)) cover
  have missed := monoCount xs (fun x => T x && !U x) (fun x => T x != U x) (by
    intro x _ h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [h.1, h.2])
  have all := Nat.mul_le_mul_left (2*B) (Nat.le_trans (splitCount xs T U) (Nat.add_le_add_left missed _))
  rw [Nat.mul_add] at all
  apply Nat.lt_of_not_ge
  intro few
  have limit := Nat.mul_le_mul_right xs.length few
  have floor := Nat.mul_le_mul_right xs.length large
  rw [Nat.mul_assoc 2 B xs.length] at balance
  rw [Nat.mul_assoc] at limit
  rw [Nat.mul_left_comm events.length 3 xs.length] at total
  omega

#print axioms goodSample
#print axioms eventBound
#print axioms noLiteral
#print axioms manyEvents

end CubicErrors
