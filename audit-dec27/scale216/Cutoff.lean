import Std
import Messages

/-! Vary only the dividing line between unpinned blue and unpinned red.
The Bisection message and color definitions are the unmodified source file. -/
namespace Cutoff216

open Bisection

/-- The first label uses the higher cutoff. -/
def Below (l h : Label) : Prop := l = h ∨ l = .blue ∧ h = .red

theorem step_mono {l h : Label} (e : Below l h) {a b a' b' : Int}
    (ha : a ≤ a') (hb : b ≤ b') : Ψ l a b ≤ Ψ h a' b' := by
  rcases e with rfl | ⟨rfl,rfl⟩
  · cases l <;> simp only [Ψ] <;> omega
  · simp only [Ψ]; omega

theorem step_neg (l : Label) (a b : Int) :
    Ψ (l.seenBy false) (-a) (-b) = - Ψ l a b := by
  cases l <;> simp [Ψ, Label.seenBy] <;> omega

/-- Discrete update on directed arcs, with their two predecessors specified by f. -/
def run {I : Type} (f : I → Bool → I) (l : I → Label) : Nat → I → Int
  | 0, _ => 0
  | k+1, i => Ψ (l i) (run f l k (f i false)) (run f l k (f i true))

theorem run_mono {I : Type} (f : I → Bool → I) (l h : I → Label)
    (e : ∀ i, Below (l i) (h i)) (k : Nat) (i : I) : run f l k i ≤ run f h k i := by
  induction k generalizing i with
  | zero => exact Int.le_refl _
  | succ k ih => exact step_mono (e i) (ih _) (ih _)

theorem run_neg {I : Type} (f : I → Bool → I) (l : I → Label) (k : Nat) (i : I) :
    run f (fun j => (l j).seenBy false) k i = -run f l k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [run, ih, step_neg]

private def votes (a b c : Int) : Nat := [a,b,c].countP (0 < ·)

private theorem votes_mono {a b c a' b' c' : Int} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    votes a b c ≤ votes a' b' c' := by
  have count {x y : Int} (h : x ≤ y) :
      (if 0 < x then 1 else 0 : Nat) ≤ (if 0 < y then 1 else 0) := by
    split <;> split <;> omega
  simp only [votes, List.countP_cons, decide_eq_true_eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (count hc)) (count hb)) (count ha)

private theorem votes_neg (a b c : Int) : votes a b c + votes (-a) (-b) (-c) ≤ 3 := by
  have count (x : Int) :
      (if 0 < x then 1 else 0 : Nat) + (if 0 < -x then 1 else 0) ≤ 1 := by
    split <;> split <;> omega
  have ca := count a
  have cb := count b
  have cc := count c
  simp only [votes, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  omega

theorem color_mono {l h : Label} (e : Below l h) {a b c a' b' c' : Int}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    colorOf l a b c = true → colorOf h a' b' c' = true := by
  have hv := votes_mono (Int.add_le_add ha (step_mono e hb hc))
    (Int.add_le_add hb (step_mono e ha hc)) (Int.add_le_add hc (step_mono e ha hb))
  rcases e with rfl | ⟨rfl,rfl⟩
  · cases l with
    | pinnedBlue | pinnedRed => exact id
    | red | blue => exact fun hc' => decide_eq_true (Nat.le_trans (of_decide_eq_true hc') hv)
  · exact fun hc' => decide_eq_true (Nat.le_trans (of_decide_eq_true hc') hv)

/-- Ties count as blue, so both colorings cannot be red. -/
theorem color_neg (l : Label) (a b c : Int) :
    colorOf l a b c = true → colorOf (l.seenBy false) (-a) (-b) (-c) = false := by
  have hv : votes (a + Ψ l b c) (b + Ψ l a c) (c + Ψ l a b) +
      votes (-a + Ψ (l.seenBy false) (-b) (-c)) (-b + Ψ (l.seenBy false) (-a) (-c))
        (-c + Ψ (l.seenBy false) (-a) (-b)) ≤ 3 := by
    rw [step_neg,step_neg,step_neg]
    have h := votes_neg (a + Ψ l b c) (b + Ψ l a c) (c + Ψ l a b)
    simpa only [Int.neg_add] using h
  cases l with
  | pinnedBlue | pinnedRed => simp [colorOf, Label.seenBy]
  | red | blue =>
    simp only [colorOf, Label.seenBy, decide_eq_true_eq, decide_eq_false_iff_not] at *
    unfold votes at hv
    omega

theorem branch_witness (u v : Int) :
    Ψ .pinnedRed u v = 5 ∧ Ψ .pinnedBlue u v = -5 ∧
    Ψ .red 5 (-5) = 0 ∧ Ψ .blue 0 0 = -1 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

theorem root_witness :
    colorOf .red 0 0 0 = true ∧ colorOf .blue 0 0 0 = false ∧
    colorOf .red (-1) 0 0 = false ∧ colorOf .blue 1 0 0 = false := by decide +kernel

/-- The rounded source bounds suffice. Scale all probabilities by 10^12. -/
theorem room :
    5000007 * 10^5 - 1 > 10^12 / 2 ∧
    10^12 - 2 * (4599386 * 10^5 - 1) = 80122800002 ∧
    3 * 80122800002 * 2^16 + 2 * 10^12 < 2 * 120200000000 * 2^16 ∧
    2 * (2^18 + 241 + 16 + 2) ≤ 525000 := by decide +kernel

/- The square of a sum of boundedly many increments, after clearing
common denominators. The real version follows by continuity. -/
private theorem square (x : Int) : x^2 = x*x := by rw [Int.pow_succ, Int.pow_one]

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg h' h'

private theorem pair (a b : Int) : a*b + b*a ≤ a^2 + b^2 := by
  have h := square_nonneg (a-b)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
  simp only [square]
  omega

private theorem cross (a : Int) (xs : List Int) :
    a*xs.sum + xs.sum*a ≤ (xs.length : Int)*a^2 + (xs.map (fun x => x^2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := pair a x
    rw [List.sum_cons, List.length_cons, List.map_cons, List.sum_cons,
      Int.natCast_add, Int.natCast_one, Int.mul_add, Int.add_mul, Int.add_mul, Int.one_mul]
    omega

theorem increments (xs : List Int) (B : Nat) (few : xs.length ≤ B) :
    xs.sum^2 ≤ (B : Int) * (xs.map (fun x => x^2)).sum := by
  have pos : 0 ≤ (xs.map (fun x => x^2)).sum := by
    induction xs with
    | nil => exact Int.le_refl _
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, square]
      exact Int.add_nonneg (square_nonneg _) (ih (by simp at few; omega))
  refine Int.le_trans ?_ (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr few) pos)
  clear pos few
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have step := cross x xs
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
      Int.natCast_add,Int.natCast_one, Int.add_mul, Int.one_mul, Int.mul_add,
      square (x + _),Int.add_mul,Int.mul_add,Int.mul_add,
      ← square x,← square xs.sum]
    omega

/-- The variance bound, the two Chebyshev constants, and the cutoff for
the unchanged rule. 95/10^7 bounds the expected fluctuation per vertex. -/
theorem fluctuation_room :
    3 * (10^7)^2 < 4 * 2^33 * 95^2 ∧
    2 * 10^7 < 5 * 2^22 ∧
    2^18 + 241 + 33 = 262418 ∧
    3 * 8012 * 50 + 100 + 95 + 5 = 1202000 ∧
    2 * 3 + 9 * 3 = 33 ∧
    2 * (2^18 + 241 + 115) = 525000 ∧
    4 * 2^16 < 2^115 := by decide +kernel

/-- N is a common probability denominator. Counts a,b are the
two monochromatic edge events. The remaining count c is the cut event.
Symmetry of the two endpoints gives 2 red = 2 a + c. -/
theorem combined (N a b c red : Nat)
    (partition : a + b + c = N) (ends : 2*red = 2*a + c)
    (redEdge : (4599418*10^5-1)*N ≤ 10^12*a)
    (blueEdge : (4599386*10^5-1)*N ≤ 10^12*b) :
    10^12*(3*c + (2*red - N) + (N - 2*red)) ≤ 2*120181000003*N := by
  omega

theorem stronger_room :
    3 * (10^7)^2 < 4 * 2^31 * 188^2 ∧
    2 * 10^7 < 2^25 ∧ 2^18 + 241 + 31 = 262416 ∧
    120181000003 + 188*10^5 + 10^5 < 120200000000 := by decide +kernel

#print axioms step_mono
#print axioms step_neg
#print axioms run_mono
#print axioms run_neg
#print axioms color_mono
#print axioms color_neg
#print axioms branch_witness
#print axioms root_witness
#print axioms room
#print axioms increments
#print axioms fluctuation_room
#print axioms combined
#print axioms stronger_room

end Cutoff216
