import Bounds
namespace Test210
open Lean.Grind

variable {G A : Type}

theorem eq_zero_at (X : List G) (w : G → Nat) (z : mass X w = 0)
    {x : G} (mem : x ∈ X) : w x = 0 := by
  induction X with
  | nil => simp at mem
  | cons y X ih =>
    change w y + mass X w = 0 at z
    rcases List.mem_cons.mp mem with e|m
    · rw [e]; omega
    · exact ih (by omega) m

theorem eq_mass_on (X : List G) (u v : G → Nat) (e : ∀ x ∈ X, u x = v x) :
    mass X u = mass X v := by
  unfold mass
  rw [List.map_congr_left e]

theorem small_dist (N B b : Nat) (lt : 64 * B < N^5)
    (raw : (N^5 - 4 * B) * b ≤ N * B) : 60 * b < N := by
  by_cases z : b = 0
  · have pos : 0 < N := by
      by_cases h : N = 0
      · simp [h] at lt
      · omega
    simpa [z] using pos
  apply Nat.lt_of_not_le
  intro h
  have strict := Nat.mul_lt_mul_of_pos_right (show 60 * B < N^5 - 4 * B by omega)
    (show 0 < b by omega)
  have t := Nat.mul_le_mul_right B h
  have e : 60*b*B = 60*B*b := by grind
  omega

theorem tight (N B b : Nat) (small : 60 * b < N)
    (low : 16 * N^4 * N * b ≤ N * B + 240 * N^4 * b^2) :
    12 * N^4 * b ≤ B := by
  have cap : 240 * N^4 * b^2 ≤ 4 * N^4 * N * b := by
    calc
      _ = (4*N^4*b)*(60*b) := by grind
      _ ≤ (4*N^4*b)*N := Nat.mul_le_mul_left _ (Nat.le_of_lt small)
      _ = _ := by grind
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N by omega)
  have e : N * (12 * N^4 * b) + 4 * N^4 * N * b = 16 * N^4 * N * b := by grind
  omega

variable [IntModule G] [IntModule A] [DecidableEq A]
variable (X : List G) (f P : G → A)

theorem exact_shift (p : cubic P) :
    rejects X 4 (fun x => f x - P x) = rejects X 4 f ∧
    wt X (fun x => f x - P x) = dist X f P := by
  constructor
  · unfold rejects errors
    apply replace
    intro x
    apply eq_mass_on
    intro ds mem
    rw [iter_sub,p ds (word_mem X 4 mem)]
    rw [show iter ds f x - 0 = iter ds f x by grind]
  · exact replace X fun x => diff_bit (f x) (P x)

theorem sandwich (uniform : Uniform X) (p : cubic P) :
    16 * X.length^4 * X.length * dist X f P ≤
      X.length * rejects X 4 f + 240 * X.length^4 * (dist X f P)^2 ∧
    rejects X 4 f ≤ 16 * X.length^4 * dist X f P := by
  obtain ⟨a,b⟩ := exact_shift X f P p
  have l := lower X (fun x => f x - P x) uniform 4
  have u := upper X (fun x => f x - P x) uniform 4
  rw [a,b] at l u
  exact ⟨l,u⟩

omit [IntModule A] in
theorem distance_positive (uniform : Uniform X) (pos : 0 < X.length)
    (ne : f ≠ P) : 0 < dist X f P := by
  apply Nat.lt_of_not_le
  intro bad
  obtain ⟨a,mem⟩ := List.exists_mem_of_length_pos pos
  apply ne
  funext x
  have e := uniform (x-a) (fun y => neBit (f y) (P y))
  have z := eq_zero_at X _ (e.trans (Nat.eq_zero_of_le_zero bad)) mem
  rw [show a+(x-a)=x by grind] at z
  simpa [neBit] using z

theorem separation (uniform : Uniform X) (pos : 0 < X.length)
    (u : cubic f) (p : cubic P) (ne : f ≠ P) :
    X.length ≤ 15 * dist X f P := by
  have z : rejects X 4 f = 0 := by
    unfold rejects errors
    refine Eq.trans ?_ ((const X 0).trans (Nat.mul_zero _))
    apply replace
    intro x
    refine Eq.trans ?_ ((const (words X 4) 0).trans (Nat.mul_zero _))
    apply eq_mass_on
    intro ds mem
    simp [u ds (word_mem X 4 mem),neBit]
  have l := (sandwich X f P uniform p).1
  rw [z,Nat.mul_zero,Nat.zero_add] at l
  have pp := Nat.mul_pos (Nat.mul_pos (show 0 < 16 by decide) (Nat.pow_pos (n:=4) pos))
    (distance_positive X f P uniform pos ne)
  apply Nat.le_of_mul_le_mul_left _ pp
  calc
    _ = 16 * X.length^4 * X.length * dist X f P := by grind
    _ ≤ _ := l
    _ = _ := by grind

theorem nearest (uniform : Uniform X) (p : cubic P) (small : 60 * dist X f P < X.length)
    (Q : G → A) (u : cubic Q) (close : dist X f Q ≤ dist X f P) : Q = P := by
  apply Classical.byContradiction
  intro h
  have sep := separation X Q P uniform (by omega) u p h
  have t := mono X fun x => tri (Q x) (f x) (P x)
  rw [plus] at t
  have e : dist X Q f = dist X f Q := by
    apply replace
    intro x
    unfold neBit
    split <;> split <;> grind
  change dist X Q P ≤ dist X Q f + dist X f P at t
  omega

/-- The nearest fourth-difference-zero function is unique. Its error rate
is between R/16 and R/12, where R is test rejection, if R < 1/64. -/
theorem calibration (uniform : Uniform X) (lt : 64 * rejects X 4 f < X.length ^ 5) :
    ∃ P : G → A, cubic P ∧
      12 * X.length^4 * dist X f P ≤ rejects X 4 f ∧
      rejects X 4 f ≤ 16 * X.length^4 * dist X f P ∧
      ∀ Q, cubic Q → dist X f Q ≤ dist X f P → Q = P := by
  obtain ⟨P,p,raw⟩ := correction X f uniform lt
  have small := small_dist _ _ _ lt raw
  have bounds := sandwich X f P uniform p
  exact ⟨P,p,tight _ _ _ small bounds.1,bounds.2,nearest X f P uniform p small⟩

#print axioms eq_zero_at
#print axioms eq_mass_on
#print axioms small_dist
#print axioms tight
#print axioms exact_shift
#print axioms sandwich
#print axioms distance_positive
#print axioms separation
#print axioms nearest
#print axioms calibration

end Test210
