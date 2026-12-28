/-! Allow an arbitrary integer displacement in the moving column of the last separator.
The induction only knows the value of one coordinate at the end. -/

namespace MatrixMortality.SL3.Endpoint

def last : Bool → List Guess → Bool
  | j, [] => j
  | j, _ :: l => last (!j) l

def moved (j : Bool) (l : List Guess) (d : ℤ) : Fin 2 → ℤ :=
  pattern j l • vec (!(last j l)) 0 (sign (!(last j l)) * d)

def At (d : ℤ) (j : Bool) (l : List Guess) (X z : ℤ) : Prop :=
  moved j l d = vec (!j) X (sign (!j) * z)

variable {j : Bool} {g : Guess} {l : List Guess} {X z u w z' d : ℤ}

theorem at_nil : At d j [] X z ↔ X = 6 + 400 * z ∧ d = z := by
  rw [At, moved, last, pattern, C', lambda_smul, vec_inj]
  cases j <;> simp [sign] <;> omega

theorem moved_cons :
    moved j (g :: l) d =
    C j • (A g.op (!j) ^ g.a • B g.op (!j) ^ g.b • moved (!j) l d) := by
  simp only [moved, last, pattern, mul_smul]

-- INSERT THE ONE-BLOCK CALCULATION

theorem excludes {b : ℤ} (pos : 0 < b) (h : At d j l (6*b + w) z) :
    ¬ Persistent b w z := by
  induction l generalizing j b w z with
  | nil =>
    have terminal := (at_nil.mp h).1
    simp only [Persistent, abs_eq_max_neg]
    omega
  | cons g l ih =>
    obtain ⟨u, w', z', carries, separator, rest⟩ := at_cons.mp h
    exact fun persistent => ih (Nat.cast_pos.2 g.b_pos) rest (persistent.next pos carries separator)

/-- No nonzero terminal offset can send the product to the horizontal axis.
The target coordinate need not be positive or divisible by six in the hypothesis. -/
theorem recover (h : At d j l X 0) :
    d = 0 ∧ ∃ n : ℕ, X = 6 * (n : ℤ) ∧ Correct n l := by
  induction l generalizing j X with
  | nil =>
    obtain ⟨first, second⟩ := at_nil.mp h
    exact ⟨second, 1, by omega, rfl⟩
  | cons g l ih =>
    obtain ⟨u, w, z', carries, separator, rest⟩ := at_cons.mp h
    obtain ⟨rfl, rfl⟩ : u = 0 ∧ w = 0 := by_contra fun active =>
      excludes (Nat.cast_pos.2 g.b_pos) rest (.inl (by simpa using (carries.active active).2))
    obtain ⟨rfl, ratio⟩ := carries.passive.2 rfl
    obtain ⟨zero, n, eq, correct⟩ := ih rest
    obtain rfl : n = g.b := by omega
    exact ⟨zero, g.a, by omega, rfl, ratio, correct⟩

theorem moved_zero : moved j l 0 = translation (pattern j l) := by
  rw [moved, mul_zero, vec_zero, ← translation_eq_smul_zero]

theorem coord :
    moved false l d = ![X, 0] ↔ d = 0 ∧ ∃ n : ℕ, X = 6 * (n : ℤ) ∧ Correct n l := by
  constructor
  · intro h
    exact recover (j := false) (by simp [At, vec, h])
  · rintro ⟨rfl, n, rfl, correct⟩
    rw [moved_zero]
    exact leaves_of_correct (j := false) correct

/-- Pull the target back, then read its component along the basis vector fixed by the final shear. -/
def test (l : List Guess) (X : ℤ) : ℤ :=
  ((pattern false l)⁻¹ • (![X, 0] : Fin 2 → ℤ)) (if last false l then 1 else 0)

theorem test_iff : test l X = 0 ↔ ∃ d, moved false l d = ![X, 0] := by
  let j := last false l
  have read (p q : ℤ) : vec (!j) p q (if j then 1 else 0) = p := by
    cases j <;> rfl
  constructor
  · intro h
    obtain ⟨p, q, eq⟩ := exists_vec (!j) ((pattern false l)⁻¹ • (![X, 0] : Fin 2 → ℤ))
    have hp : p = 0 := by
      change ((pattern false l)⁻¹ • (![X, 0] : Fin 2 → ℤ)) (if j then 1 else 0) = 0 at h
      rwa [eq, read] at h
    subst p
    refine ⟨sign (!j) * q, ?_⟩
    have both : sign (!j) * (sign (!j) * q) = q := by cases j <;> simp
    change pattern false l • vec (!j) 0 (sign (!j) * (sign (!j) * q)) = _
    rw [both, ← eq, smul_inv_smul]
  · rintro ⟨d, eq⟩
    unfold test
    rw [← eq, moved, inv_smul_smul]
    exact read _ _

theorem scalar : test l X = 0 ↔ ∃ n : ℕ, X = 6 * (n : ℤ) ∧ Correct n l := by
  simp only [test_iff, coord, exists_eq_left]

theorem exactOne : test l X = 0 ↔ translation (pattern false l) = ![X, 0] := by
  rw [scalar, ← moved_zero, coord]
  simp

theorem original {N : ℕ} :
    translation (pattern false l) = ![6 * (N : ℤ), 0] ↔ Correct N l := by
  rw [← exactOne, scalar]
  constructor
  · rintro ⟨n, eq, correct⟩
    obtain rfl : n = N := by omega
    exact correct
  · exact fun h => ⟨N, rfl, h⟩

end MatrixMortality.SL3.Endpoint
