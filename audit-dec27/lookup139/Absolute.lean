import Std

namespace Absolute139

-- Integer weights allow exact use with a common denominator.
variable {P F A : Type}

def mass (ps : List P) (f : P → Int) : Nat :=
  (ps.map (fun p => (f p).natAbs)).sum

theorem triangle (ps : List P) (f g : P → Int) :
    mass ps (fun p => f p + g p) ≤ mass ps f + mass ps g := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have := Int.natAbs_add_le (f p) (g p)
    simp only [mass, List.map_cons, List.sum_cons] at *
    omega

def switch (b : Bool) (x : Int) : Int := if b then -x else x

theorem sign_irrelevant (ps : List P) (s : P → Bool) (f : P → Int) :
    mass ps (fun p => switch (s p) (f p)) = mass ps f := by
  have h (p : P) : (switch (s p) (f p)).natAbs = (f p).natAbs := by
    cases s p <;> simp [switch]
  simp only [mass,h]

def merge (fs : List F) (s : F → P → Bool) (e : F → P → Int) (p : P) : Int :=
  (fs.map (fun f => switch (s f p) (e f p))).sum

theorem frozen_bound (ps : List P) (fs : List F) (s : F → P → Bool) (e : F → P → Int)
    (cap : Nat) (hard : ∀ f, mass ps (e f) ≤ cap) :
    mass ps (merge fs s e) ≤ fs.length * cap := by
  induction fs with
  | nil =>
    clear hard
    induction ps with
    | nil => simp [mass]
    | cons p ps ih =>
      simp [mass, merge] at ih ⊢
      exact ih
  | cons f fs ih =>
    have h := triangle ps (fun p => switch (s f p) (e f p)) (merge fs s e)
    rw [sign_irrelevant] at h
    rw [List.length_cons, Nat.succ_mul]
    change mass ps (fun p => switch (s f p) (e f p) + merge fs s e p) ≤ _
    have := hard f
    omega

-- Each shuffle permutes the good base tables. The lists can have repetitions.
theorem interchange (xs : List A) (ps : List P) (q : A → P → Nat) :
    (xs.map (fun x => (ps.map (q x)).sum)).sum =
    (ps.map (fun p => (xs.map (fun x => q x p)).sum)).sum := by
  induction xs with
  | nil =>
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa using ih
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons] at *
      omega

theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem reshuffle (xs : List A) (ps : List P) (score : A → Nat) (change : A → P → A)
    (inv : ∀ p, (xs.map (fun x => change x p)).Perm xs)
    (bound : Nat) (each : ∀ x, (ps.map (fun p => score (change x p))).sum ≤ bound) :
    ps.length * (xs.map score).sum ≤ xs.length * bound := by
  have h (p : P) : (xs.map (fun x => score (change x p))).sum = (xs.map score).sum := by
    simpa only [List.map_map,Function.comp_def] using perm_sum ((inv p).map score)
  have total : (xs.map (fun x => (ps.map (fun p => score (change x p))).sum)).sum ≤ xs.length * bound := by
    clear h inv
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := each x
      omega
  rw [interchange xs ps (fun x p => score (change x p))] at total
  simp only [h] at total
  have const (b : Nat) : (ps.map (fun _ => b)).sum = ps.length * b := by
    clear total inv each
    induction ps with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih, Nat.add_comm]
  rwa [const] at total

#print axioms triangle
#print axioms sign_irrelevant
#print axioms frozen_bound
#print axioms interchange
#print axioms perm_sum
#print axioms reshuffle
end Absolute139
