import Central

namespace Audit208

def digit (r : Nat) (b : Bool) : Int := if r%3 = 0 then 0 else if r%3 = 2 then 1 else if b then 1 else 0
def profile (m j t : Nat) : Int := digit (t+j) (decide (m < t))

theorem profile_bit (m j t : Nat) : profile m j t = 0 ∨ profile m j t = 1 := by
  unfold profile digit
  split
  · exact .inl rfl
  split
  · exact .inr rfl
  split <;> simp

theorem periodic (t k : Nat) (b : Bool) : digit (t+k) b = digit (t%3+k) b := by
  unfold digit
  have eq : (t+k)%3 = (t%3+k)%3 := by omega
  rw [eq]

def faceOK (a b c d : Int) : Prop :=
  2 ∣ a-3*b+3*c-d ∨ 3 ∣ a-3*b+3*c-d

theorem profile_faces (m j t : Nat) :
    faceOK (profile m j t) (profile m j (t+1)) (profile m j (t+2)) (profile m j (t+3)) := by
  have test : ∀ (r : Fin 3) (a b c d : Bool),
      (2:Int) ∣ digit r.val a - 3*digit (r.val+1) b + 3*digit (r.val+2) c - digit (r.val+3) d ∨
      (3:Int) ∣ digit r.val a - 3*digit (r.val+1) b + 3*digit (r.val+2) c - digit (r.val+3) d := by
    decide +kernel
  unfold profile
  have h0 (b : Bool) : digit (t+j) b = digit ((t+j)%3) b := periodic (t+j) 0 b
  have h (k : Nat) (b : Bool) : digit (t+k+j) b = digit ((t+j)%3+k) b := by
    rw [show t+k+j = t+j+k by omega, periodic]
  rw [h0,h 1,h 2,h 3]
  exact test ⟨(t+j)%3,by omega⟩ _ _ _ _

theorem profile_sum (m t : Nat) :
    profile m 0 t + profile m 1 t + profile m 2 t = 1 + (if m < t then 1 else 0) := by
  have test : ∀ (r : Fin 3) (b : Bool),
      digit r.val b + digit (r.val+1) b + digit (r.val+2) b = 1 + (if b then 1 else 0) := by
    decide +kernel
  unfold profile
  rw [periodic t 0,periodic t 1,periodic t 2]
  simpa using test ⟨t%3,by omega⟩ (decide (m<t))

/-- Partial binomial sum, upper limit q excluded. -/
def weighted (n : Nat) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | q+1 => weighted n f q + (bc n q : Int)*f q

def step (f : Nat → Int) (t : Nat) : Int := f (t+1) - f t
def jump (m t : Nat) : Int := if m = t then 1 else 0

theorem jumps (m t : Nat) :
    step (profile m 0) t + step (profile m 1) t + step (profile m 2) t = jump m t := by
  have h := profile_sum m t
  have k := profile_sum m (t+1)
  unfold step jump
  split <;> split at h <;> split at k <;> omega

theorem weighted_jump (m n q : Nat) :
    weighted n (jump m) q = if m < q then (bc n m : Int) else 0 := by
  induction q with
  | zero => simp [weighted]
  | succ q ih =>
    rw [weighted, ih]
    by_cases h : m = q
    · subst q; simp [jump]
    have eq : (m < q+1) = (m < q) := propext (by omega)
    simp [jump,h,eq]

theorem weighted_sum (m n q : Nat) :
    weighted n (step (profile m 0)) q + weighted n (step (profile m 1)) q +
    weighted n (step (profile m 2)) q = weighted n (jump m) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [weighted]
    rw [← jumps m q, Int.mul_add, Int.mul_add]
    omega

/-- Unnormalized first-level sum before absolute values. The divisor is 4^m. -/
def score (m j : Nat) : Int :=
  ((2*m+1 : Nat) : Int) * weighted (2*m) (step (profile m j)) (2*m+1)

theorem score_sum (m : Nat) :
    score m 0 + score m 1 + score m 2 = (((2*m+1)*central m : Nat) : Int) := by
  unfold score
  rw [← Int.mul_add,← Int.mul_add,weighted_sum,weighted_jump]
  have h : m < 2*m+1 := by omega
  simp only [h, ite_true]
  exact (Int.natCast_mul _ _).symm

theorem violates (m : Nat) (hm : 132*132 ≤ m) :
    ∃ j : Nat, j < 3 ∧ 44 * (4^m : Int) < score m j ∧
      ∀ t, faceOK (profile m j t) (profile m j (t+1)) (profile m j (t+2)) (profile m j (t+3)) := by
  have huge := Int.ofNat_lt.mpr (exceeds m hm)
  rw [← score_sum m, Int.natCast_mul, Int.natCast_pow] at huge
  change 132 * (4^m : Int) < score m 0 + score m 1 + score m 2 at huge
  have choice : 44*(4^m:Int) < score m 0 ∨ 44*(4^m:Int) < score m 1 ∨
      44*(4^m:Int) < score m 2 := by omega
  rcases choice with h | h | h
  · exact ⟨0, by decide, h, profile_faces m 0⟩
  · exact ⟨1, by decide, h, profile_faces m 1⟩
  · exact ⟨2, by decide, h, profile_faces m 2⟩

#print axioms profile_bit
#print axioms periodic
#print axioms profile_faces
#print axioms profile_sum
#print axioms jumps
#print axioms weighted_jump
#print axioms weighted_sum
#print axioms score_sum
#print axioms violates

end Audit208
