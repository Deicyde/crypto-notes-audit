import Std

/-! Rank of a scalar linear test at the all-ones point.
The recurrence counts assignments in the effective layered graph, with
one field coefficient per variable on each edge. -/

namespace Rank159

/-- Sum over subsets of the next layer. Each reached vertex has x choices
of a nonempty block, while each unreached vertex has one empty choice.
The continuation counts assignments to the remaining layers. -/
def subsets : Nat → Nat → (Nat → Nat) → Nat
  | 0, _, f => f 0
  | w+1, x, f => subsets w x f + x * subsets w x (fun i => f (i+1))

/-- Given p current vertices of which r are reached, count completions
that reach the single final vertex. Hidden layers have the listed widths. -/
def paths (B n : Nat) : List Nat → Nat → Nat → Nat
  | [], p, r => B ^ (n*(p-r)) * (B ^ (n*r) - 1)
  | w::ws, p, r => B ^ (n*(p-r)*w) * subsets w (B ^ (n*r) - 1) (paths B n ws w)

/-- The complementary count with no source-to-sink path. -/
def noPaths (B n : Nat) : List Nat → Nat → Nat → Nat
  | [], p, r => B ^ (n*(p-r))
  | w::ws, p, r => B ^ (n*(p-r)*w) * subsets w (B ^ (n*r) - 1) (noPaths B n ws w)

/-- The number of independent slots from the current layer onward. -/
def slots (n : Nat) : List Nat → Nat → Nat
  | [], p => n*p
  | w::ws, p => n*p*w + slots n ws w

variable {B w n p r : Nat}

theorem subsetMass {f g : Nat → Nat} {x C : Nat}
    (h : ∀ i ≤ w, f i + g i = C) :
    subsets w x f + subsets w x g = (x+1)^w * C := by
  induction w generalizing f g with
  | zero => simpa [subsets] using h 0 (Nat.le_refl _)
  | succ w ih =>
    have h₁ := ih (f := f) (g := g) (fun i hi => h i (by omega))
    have h₂ := ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i hi => h (i+1) (by omega))
    rw [subsets, subsets, Nat.add_add_add_comm, h₁, ← Nat.mul_add, h₂,
      Nat.pow_succ, Nat.mul_comm _ (x+1), Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem mass (ws : List Nat) (hB : 0 < B) (hr : r ≤ p) :
    paths B n ws p r + noPaths B n ws p r = B ^ slots n ws p := by
  induction ws generalizing p r with
  | nil =>
    have pos := Nat.one_le_pow (n*r) B hB
    rw [paths, noPaths, slots, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pos, ← Nat.pow_add,
      ← Nat.mul_add, Nat.sub_add_cancel hr]
  | cons w ws ih =>
    have pos := Nat.one_le_pow (n*r) B hB
    rw [paths, noPaths, ← Nat.mul_add, subsetMass (fun i hi => ih hi), Nat.sub_add_cancel pos,
      ← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
      ← Nat.add_mul, ← Nat.mul_add, Nat.sub_add_cancel hr, slots]

theorem powerDivides (B : Nat) {e : Nat} (h : 0 < e) : B ∣ B^e := by
  simpa using (Nat.pow_dvd_pow B (show 1 ≤ e from h))

theorem powerLessOne (hB : 0 < B) {e : Nat} (he : 0 < e) : B.Coprime (B^e - 1) := by
  unfold Nat.Coprime
  apply Nat.dvd_one.mp
  have both := Nat.gcd_dvd B (B^e-1)
  have div := Nat.dvd_trans both.1 (powerDivides B he)
  have id : B^e = (B^e-1) + 1 := by have := Nat.one_le_pow e B hB; omega
  exact (Nat.dvd_add_right both.2).mp (id ▸ div : B.gcd (B^e-1) ∣ (B^e-1)+1)

theorem sumDivides {x : Nat} {f : Nat → Nat} (h : ∀ i ≤ w, B ∣ f i) :
    B ∣ subsets w x f := by
  induction w generalizing f with
  | zero => exact h 0 (Nat.le_refl _)
  | succ w ih =>
    rw [subsets]
    refine Nat.dvd_add (ih fun i hi => h i (by omega)) ?_
    exact Nat.dvd_trans (ih (f := fun i => f (i+1)) fun i hi => h (i+1) (by omega))
      (Nat.dvd_mul_left _ x)

theorem sumCoprime {x : Nat} {f : Nat → Nat} (hx : B.Coprime x)
    (h : ∀ i < w, B ∣ f i) (top : B.Coprime (f w)) : B.Coprime (subsets w x f) := by
  induction w generalizing f with
  | zero => exact top
  | succ w ih =>
    have ls : B ∣ subsets w x f := sumDivides fun i hi => h i (by omega)
    have rs := hx.mul_right (ih (f := fun i => f (i+1)) (fun i hi => h (i+1) (by omega)) top)
    obtain ⟨c, eq⟩ := ls
    unfold Nat.Coprime
    rw [subsets, eq, Nat.add_comm, Nat.gcd_add_mul_left_right]
    exact rs.gcd_eq_one

theorem missing (ws : List Nat) (hw : ∀ v ∈ ws, 0 < v) (hn : 0 < n) (hr : r < p) :
    B ∣ paths B n ws p r := by
  have h := Nat.mul_pos hn (show 0 < p-r by omega)
  cases ws with
  | nil => exact Nat.dvd_trans (powerDivides B h) (Nat.dvd_mul_right _ _)
  | cons w ws =>
    exact Nat.dvd_trans (powerDivides B (Nat.mul_pos h (hw w (by simp)))) (Nat.dvd_mul_right _ _)

theorem full (ws : List Nat) (hw : ∀ v ∈ ws, 0 < v)
    (hB : 0 < B) (hn : 0 < n) (hp : 0 < p) : B.Coprime (paths B n ws p p) := by
  have base := powerLessOne hB (Nat.mul_pos hn hp)
  induction ws generalizing p with
  | nil => simpa [paths] using base
  | cons w ws ih =>
    have pos := hw w (by simp)
    have rest : ∀ v ∈ ws, 0 < v := fun v hv => hw v (by simp [hv])
    simp only [paths, Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.pow_zero, Nat.one_mul]
    exact sumCoprime base (fun i hi => missing ws rest hn hi)
      (ih rest pos (powerLessOne hB (Nat.mul_pos hn pos)))

theorem slotsHidden (m : Nat) :
    slots n (List.replicate m w) w = m*(n*w*w)+n*w := by
  induction m with
  | zero => simp [slots]
  | succ m ih =>
    rw [List.replicate_succ, slots, ih, Nat.succ_mul]
    omega

theorem slotsFormula (m : Nat) :
    slots n (List.replicate (m+1) w) 1 = n*(2*w + m*w^2) := by
  rw [List.replicate_succ, slots, slotsHidden]
  simp only [Nat.mul_one, Nat.pow_two, Nat.mul_add, Nat.mul_assoc]
  rw [Nat.mul_left_comm m n, ← Nat.mul_assoc n 2, Nat.mul_comm n 2, Nat.mul_assoc]
  omega

theorem reduced (ws : List Nat) (hw : ∀ v ∈ ws, 0 < v) (hB : 0 < B) (hn : 0 < n) :
    (B ^ slots n ws 1).Coprime (paths B n ws 1 1) :=
  (full ws hw hB hn (by decide : 0 < 1)).pow_left _

/-- Equal fractions with B^k as the other denominator force at least
the stated number of iid B-way draws. -/
theorem drawBound {k t : Nat} (ws : List Nat) (hw : ∀ v ∈ ws, 0 < v)
    (hB : 1 < B) (hn : 0 < n)
    (equal : paths B n ws 1 1 * B^k = B ^ slots n ws 1 * t) :
    slots n ws 1 ≤ k := by
  have d := (reduced ws hw (by omega : 0 < B) hn).dvd_of_dvd_mul_left
    (show B ^ slots n ws 1 ∣ paths B n ws 1 1 * B^k from ⟨t,equal⟩)
  have z := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < B)) d
  apply Nat.le_of_not_lt
  intro small
  exact (Nat.not_lt.mpr z) (Nat.pow_lt_pow_right hB (by omega))

theorem programDrawBound {m k t : Nat} (hw : 0 < w) (hB : 1 < B) (hn : 0 < n)
    (equal : paths B n (List.replicate (m+1) w) 1 1 * B^k = B ^ (n*(2*w + m*w^2)) * t) :
    n*(2*w + m*w^2) ≤ k := by
  rw [← slotsFormula] at equal ⊢
  exact drawBound _ (fun v hv => by have h := List.eq_of_mem_replicate hv; omega) hB hn equal

#print axioms subsetMass
#print axioms mass
#print axioms powerDivides
#print axioms powerLessOne
#print axioms sumDivides
#print axioms sumCoprime
#print axioms missing
#print axioms full
#print axioms slotsHidden
#print axioms slotsFormula
#print axioms reduced
#print axioms drawBound
#print axioms programDrawBound

end Rank159
