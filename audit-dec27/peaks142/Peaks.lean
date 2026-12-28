import Std

/- A conditional, finite-parameter proof. Program existence, the geometric
   realizations of moves and their two padding gadgets are separate obligations. -/
namespace Peaks142

/-- Removing A with link ∂B and inserting B with link ∂A. -/
theorem change (a b old new : Nat) (ha : 0 < a) (hb : 0 < b) (h : a + b = 6)
    (count : new + (2^b - 1) = old + (2^a - 1)) :
    new ≤ old + 30 ∧ old ≤ new + 30 ∧ new % 6 = old % 6 ∧
    (a = 5 → new = old + 30) ∧ (a = 4 → new = old + 12) := by
  have cases : (a = 1 ∧ b = 5) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 3) ∨
      (a = 4 ∧ b = 2) ∨ (a = 5 ∧ b = 1) := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Nat.reducePow, Nat.reduceSub] at count <;> omega

theorem congruence (v e t r s : Nat)
    (euler : v + t + s = 2 + e + r) (ridges : 2 * r = 5 * s)
    (links : 2 * e + 4 * r = 3 * t + 5 * s) :
    (1 + v + e + t + r + s) % 6 = 3 ∧ (v + e + t + r + s) % 6 = 2 ∧
    (1 + v + e + t + r + s) + 30 * v = 63 + 12 * e := by omega

theorem uniqueProfile (v e t r s t' r' s' : Nat)
    (euler : v + t + s = 2 + e + r) (ridges : 2 * r = 5 * s)
    (links : 2 * e + 4 * r = 3 * t + 5 * s)
    (euler' : v + t' + s' = 2 + e + r') (ridges' : 2 * r' = 5 * s')
    (links' : 2 * e + 4 * r' = 3 * t' + 5 * s') :
    t = t' ∧ r = r' ∧ s = s' := by omega

/-- The gap 23 in units of six really is unattainable by these two blocks. -/
theorem lastGap : ¬ ∃ a b : Nat, 30 * a + 42 * b = 138 := by omega

theorem coins (k : Nat) (h : 24 ≤ k) : ∃ a b : Nat, 5 * a + 7 * b = k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < 29
    · have : k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact ⟨2, 2, rfl⟩
      · exact ⟨5, 0, rfl⟩
      · exact ⟨1, 3, rfl⟩
      · exact ⟨4, 1, rfl⟩
      · exact ⟨0, 4, rfl⟩
    · obtain ⟨a, b, hab⟩ := ih (k-5) (by omega) (by omega)
      exact ⟨a+1, b, by omega⟩

def envelope (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | n+1 => max (envelope g n) (g (n+1))

theorem covers {g : Nat → Nat} {i n : Nat} (h : i ≤ n) : g i ≤ envelope g n := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i
            exact Nat.le_refl _
  | succ n ih =>
    rw [envelope]
    by_cases hi : i = n+1
    · subst i
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

variable {X : Type} (size : X → Nat) (move : X → X → Prop) (goal yes : X → Prop)

/-- A path records the exact number of edges. Its cap includes both ends. -/
inductive Path (limit : Nat) : X → Nat → Prop
  | stop {x} : size x ≤ limit → goal x → Path limit x 0
  | step {x y n} : size x ≤ limit → move x y → Path limit y n → Path limit x (n+1)

def small (x : X) (limit : Nat) := ∃ n, Path size move goal limit x n

def extendsTo (x y : X) : Prop :=
  yes y ∧ ∀ t, size y ≤ t → small size move goal y t → small size move goal x t

variable (vertices edges : X → Nat)

theorem pad
    (one : ∀ x, yes x → ∃ y, move x y ∧ yes y ∧ size y = size x + 30 ∧
      vertices y = vertices x + 1 ∧ edges y = edges x + 5)
    (two : ∀ x, yes x → ∃ y z, move x y ∧ move y z ∧ yes z ∧
      size y = size x + 30 ∧ size z = size x + 42 ∧
      vertices z = vertices x + 1 ∧ edges z = edges x + 6)
    (x : X) (hx : yes x) (a b : Nat) :
    ∃ z, size z = size x + 30*a + 42*b ∧
      vertices z = vertices x + a + b ∧ edges z = edges x + 5*a + 6*b ∧
      extendsTo size move goal yes x z := by
  induction a generalizing x with
  | succ a ih =>
    obtain ⟨y, hxy, hy, sy, vy, ey⟩ := one x hx
    obtain ⟨z, sz, vz, ez, hz, back⟩ := ih y hy
    refine ⟨z, by omega, by omega, by omega, hz, fun t ht path => ?_⟩
    obtain ⟨n, p⟩ := back t ht path
    exact ⟨n+1, .step (by omega) hxy p⟩
  | zero =>
    induction b generalizing x with
    | zero => exact ⟨x, by omega, by omega, by omega, hx, fun _ _ h => h⟩
    | succ b ih =>
      obtain ⟨y, w, xy, yw, hw, sy, sw, vw, ew⟩ := two x hx
      obtain ⟨z, sz, vz, ez, hz, back⟩ := ih w hw
      refine ⟨z, by omega, by omega, by omega, hz, fun t ht path => ?_⟩
      obtain ⟨n, p⟩ := back t ht path
      exact ⟨n+2, .step (by omega) xy (.step (by omega) yw p)⟩

/-- The target depends on j alone. In coordinates a=6v-e and b=e-5v its
    size is 63+30a+42b. Set aside 24 units of six for the remainder. -/
def base (j : Nat) := (j - 207) / 72
def remainder (j : Nat) := (j - 63 - 72 * base j) / 6
def right (j : Nat) := 3 * remainder j % 5
def left (j : Nat) := (remainder j - 7 * right j) / 5
def first (j : Nat) := base j + left j
def second (j : Nat) := base j + right j

theorem coordinates (j : Nat) (h : 207 ≤ j) (hr : j % 6 = 3) :
    j = 63 + 30 * first j + 42 * second j ∧ base j ≤ first j ∧ base j ≤ second j := by
  have r : 24 ≤ remainder j ∧ j = 63 + 72 * base j + 6 * remainder j := by
    unfold remainder base
    omega
  have c : 5 * left j + 7 * right j = remainder j := by
    unfold left right
    omega
  unfold first second
  omega

def price (x : X) := 207 + 72 * (6 * size x)
def profile (j : Nat) (x : X) :=
  vertices x = first j + second j ∧ edges x = 5 * first j + 6 * second j

theorem profilePad
    (one : ∀ x, yes x → ∃ y, move x y ∧ yes y ∧ size y = size x + 30 ∧
      vertices y = vertices x + 1 ∧ edges y = edges x + 5)
    (two : ∀ x, yes x → ∃ y z, move x y ∧ move y z ∧ yes z ∧
      size y = size x + 30 ∧ size z = size x + 42 ∧
      vertices z = vertices x + 1 ∧ edges z = edges x + 6)
    (x : X) (hx : yes x)
    (shape : vertices x ≤ size x ∧ edges x ≤ size x ∧ size x + 30 * vertices x = 63 + 12 * edges x)
    (j : Nat) (h : price size x ≤ j) (hr : j % 6 = 3) :
    ∃ z, size z = j ∧ profile vertices edges j z ∧ extendsTo size move goal yes x z := by
  unfold price at h
  obtain ⟨eq, lf, rt⟩ := coordinates j (by omega) hr
  have floor : 6 * size x ≤ base j := by unfold base; omega
  let a := first j + edges x - 6 * vertices x
  let b := second j + 5 * vertices x - edges x
  obtain ⟨z, sz, vz, ez, back⟩ := pad size move goal yes vertices edges one two x hx a b
  unfold a b at sz vz ez
  exact ⟨z, by omega, ⟨by omega, by omega⟩, back⟩

variable (D : Nat → Nat → X)

def boundary (n : Nat) :=
  envelope (fun k => envelope (fun e => price size (D e k)) k) n + n + 1

theorem room (p n : Nat) (h : p ≤ n) : price size (D p n) ≤ boundary size D n := by
  have h₁ := covers (g := fun e => price size (D e n)) h
  have h₂ := covers (g := fun k => envelope (fun e => price size (D e k)) k) (Nat.le_refl n)
  unfold boundary
  omega

theorem intervals (p j : Nat) (h : boundary size D p ≤ j) :
    ∃ n, p ≤ n ∧ boundary size D n ≤ j ∧ j < boundary size D (n+1) := by
  suffices ∀ k m, p ≤ m → j ≤ m + k → boundary size D m ≤ j →
      ∃ n, p ≤ n ∧ boundary size D n ≤ j ∧ j < boundary size D (n+1) from
    this j p (Nat.le_refl _) (by omega) h
  intro k
  induction k with
  | zero => intro m _ _ hm
            unfold boundary at hm
            omega
  | succ k ih =>
    intro m pm hk hm
    by_cases hnext : boundary size D (m+1) ≤ j
    · exact ih (m+1) (by omega) (by omega) hnext
    · exact ⟨m, pm, hm, by omega⟩

def budget (f : Nat → Nat) (n : Nat) :=
  envelope (fun j => max j (f j)) (boundary size D (n+1))

/-- The program receives e as data. Only the proof specializes e to its index. -/
theorem allSizes (f : Nat → Nat) (halts : Nat → Nat → Nat → Prop)
    (rep : ∀ e n, yes (D e n) ↔ halts e e n)
    (sound : ∀ e n t, small size move goal (D e n) t → yes (D e n))
    (program : ∃ p, ∀ e n, halts p e n ↔ ¬ small size move goal (D e n) (budget size D f n))
    (shape : ∀ x, yes x → vertices x ≤ size x ∧ edges x ≤ size x ∧
      size x + 30 * vertices x = 63 + 12 * edges x)
    (one : ∀ x, yes x → ∃ y, move x y ∧ yes y ∧ size y = size x + 30 ∧
      vertices y = vertices x + 1 ∧ edges y = edges x + 5)
    (two : ∀ x, yes x → ∃ y z, move x y ∧ move y z ∧ yes z ∧
      size y = size x + 30 ∧ size z = size x + 42 ∧
      vertices z = vertices x + 1 ∧ edges z = edges x + 6) :
    ∃ threshold, ∀ j, threshold ≤ j → j % 6 = 3 →
      ∃ z, size z = j ∧ profile vertices edges j z ∧ yes z ∧ ¬ small size move goal z (f j) := by
  obtain ⟨p, hp⟩ := program
  refine ⟨boundary size D p, fun j hj hjr => ?_⟩
  obtain ⟨n, pn, low, high⟩ := intervals size D p j hj
  have iff := (rep p n).trans (hp p n)
  have no : ¬ small size move goal (D p n) (budget size D f n) :=
    fun r => iff.mp (sound p n _ r) r
  have hy := iff.mpr no
  have gap := room size D p n pn
  obtain ⟨z, eq, pr, hz, back⟩ :=
    profilePad size move goal yes vertices edges one two _ hy (shape _ hy) j (by omega) hjr
  refine ⟨z, eq, pr, hz, ?_⟩
  have env : max j (f j) ≤ budget size D f n :=
    covers (g := fun j => max j (f j)) (Nat.le_of_lt high)
  rintro ⟨m, path⟩
  apply no
  apply back _ (by omega)
  refine ⟨m, ?_⟩
  clear back eq pr hz
  induction path with
  | stop h g => exact .stop (by omega) g
  | step h edge _ ih => exact .step (by omega) edge ih

/-- Forget a large prior cap. If there are at most k steps, the new cap suffices. -/
theorem recap (growth : ∀ x y, move x y → size y ≤ size x + 30)
    {x : X} {n u t : Nat} (path : Path size move goal u x n)
    (fits : size x + 30*n ≤ t) : Path size move goal t x n := by
  induction path with
  | stop hx g => exact .stop (by omega) g
  | @step x y n _ edge _ ih =>
    have := growth x y edge
    exact .step (by omega) edge (ih (by omega))

theorem noShort (growth : ∀ x y, move x y → size y ≤ size x + 30)
    {x : X} {k : Nat} (hard : ¬ small size move goal x (size x + 30*k))
    {u n : Nat} (path : Path size move goal u x n) : k < n := by
  by_cases h : k < n
  · exact h
  · exact False.elim (hard ⟨n, recap size move goal growth path (by omega)⟩)

#print axioms recap
#print axioms noShort
#print axioms change
#print axioms congruence
#print axioms uniqueProfile
#print axioms lastGap
#print axioms coins
#print axioms covers
#print axioms pad
#print axioms coordinates
#print axioms profilePad
#print axioms room
#print axioms intervals
#print axioms allSizes
end Peaks142
