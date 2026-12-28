import Std

/- Finite certificates for the nonconstant rows and permitted positive bins.
   The two scales may differ when comparing to another rational histogram. -/
namespace LP201

abbrev Vec := Nat → Int
abbrev Mat := Nat → Nat → Int

def total (s : List Nat) (f : Vec) : Int := (s.map f).sum

theorem total_add (s : List Nat) (f g : Vec) :
    total s (fun i => f i + g i) = total s f + total s g := by
  induction s with
  | nil => simp [total]
  | cons i s ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem total_mul (s : List Nat) (c : Int) (f : Vec) :
    total s (fun i => c * f i) = c * total s f := by
  induction s with
  | nil => simp [total]
  | cons i s ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    rw [ih]

theorem total_nonneg (s : List Nat) (f : Vec) (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ total s f := by
  induction s with
  | nil => simp [total]
  | cons i s ih =>
    exact Int.add_nonneg (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem exchange (s t : List Nat) (f : Mat) :
    total s (fun i => total t (f i)) = total t (fun j => total s (fun i => f i j)) := by
  induction s with
  | nil =>
    change 0 = total t (fun _ => 0)
    induction t with
    | nil => rfl
    | cons j t ih => exact ih.trans (Int.zero_add _).symm
  | cons i s ih =>
    change total t (f i) + total s (fun k => total t (f k)) =
      total t (fun j => f i j + total s (fun k => f k j))
    rw [total_add, ih]

/-- P 0 is the scale for a primal witness, Q 0 for dual multipliers.
    W includes only the allowed positive weights. J omits the constant row. -/
def row (K : Mat) (W : List Nat) (P : Vec) (j : Nat) :=
  K j 0 * P 0 + total W (fun w => K j w * P w)

def col (K : Mat) (J : List Nat) (Q : Vec) (w : Nat) :=
  Q 0 + total J (fun j => Q j * K j w)

def size (W : List Nat) (P : Vec) := P 0 + total W P

def bound (K : Mat) (J : List Nat) (Q : Vec) := Q 0 + total J (fun j => Q j * K j 0)

def Primal (K : Mat) (J W : List Nat) (P : Vec) : Prop :=
  0 < P 0 ∧ (∀ w ∈ W, 0 ≤ P w) ∧ (∀ j ∈ J, 0 ≤ row K W P j)

def Dual (K : Mat) (J W : List Nat) (Q : Vec) : Prop :=
  0 < Q 0 ∧ (∀ j ∈ J, 0 ≤ Q j) ∧ (∀ w ∈ W, col K J Q w ≤ 0)

/-- Exact gap, with the contributions of both types of slack exposed. -/
theorem identity (K : Mat) (J W : List Nat) (P Q : Vec) :
    P 0 * bound K J Q - Q 0 * size W P =
      total J (fun j => Q j * row K W P j) +
      total W (fun w => P w * (-col K J Q w)) := by
  have a : total J (fun j => Q j * row K W P j) =
      P 0 * total J (fun j => Q j * K j 0) +
      total J (fun j => total W (fun w => Q j * (K j w * P w))) := by
    simp only [row, Int.mul_add, total_add, total_mul]
    congr 1
    rw [← total_mul]
    congr 1
    funext j
    grind
  have b : total W (fun w => P w * (-col K J Q w)) =
      (-Q 0) * total W P + total W (fun w => (-1) * total J (fun j => Q j * (K j w * P w))) := by
    rw [← total_mul, ← total_add]
    congr 1
    funext w
    unfold col
    have c : total J (fun j => Q j * (K j w * P w)) =
        P w * total J (fun j => Q j * K j w) := by
      rw [← total_mul]
      congr 1
      funext j
      grind
    rw [c]
    grind
  rw [a, b, exchange J W (fun j w => Q j * (K j w * P w)), total_mul W (-1)]
  unfold bound size
  grind

theorem weakDuality (K : Mat) (J W : List Nat) (P Q : Vec)
    (p : Primal K J W P) (q : Dual K J W Q) :
    Q 0 * size W P ≤ P 0 * bound K J Q := by
  apply Int.sub_nonneg.mp
  rw [identity]
  exact Int.add_nonneg
    (total_nonneg J _ fun j hj => Int.mul_nonneg (q.2.1 j hj) (p.2.2 j hj))
    (total_nonneg W _ fun w hw => Int.mul_nonneg (p.2.1 w hw) (Int.neg_nonneg.mpr (q.2.2 w hw)))

theorem optimal (K : Mat) (J W : List Nat) (P Q : Vec)
    (p : Primal K J W P) (q : Dual K J W Q)
    (den : Q 0 = P 0) (hit : bound K J Q = size W P) :
    Primal K J W P ∧ ∀ X, Primal K J W X → P 0 * size W X ≤ X 0 * size W P := by
  refine ⟨p, fun X x => ?_⟩
  have h := weakDuality K J W X Q x q
  rw [den, hit] at h
  exact h

#print axioms exchange
#print axioms identity
#print axioms weakDuality
#print axioms optimal

/-- Multiply successively by (1 - t) for the first w factors, then (1 + t). -/
def poly (w : Nat) : Nat → List Int
  | 0 => [1]
  | n+1 =>
    let u := poly w n
    List.zipWith (fun a b => if n < w then a - b else a + b) (u ++ [0]) (0 :: u)

def K9 (j w : Nat) : Int := (poly w 9).getD j 0

def J9 := [1,2,3,4,5,6,7,8,9]
def W9 := [3,4,5,6,7,8,9]
def P9 : Vec := fun w => ([6,0,0,56,84,48,32,24,6,0] : List Int).getD w 0
def Q9 : Vec := fun j => ([6,4,2,1,0,0,0,1,2,4] : List Int).getD j 0

theorem primal9 : Primal K9 J9 W9 P9 := by
  have p : W9.all (fun w => decide (0 ≤ P9 w)) = true := by decide
  have a : J9.all (fun j => decide (0 ≤ row K9 W9 P9 j)) = true := by decide +kernel
  exact ⟨by decide, fun w hw => of_decide_eq_true (List.all_eq_true.mp p w hw),
    fun j hj => of_decide_eq_true (List.all_eq_true.mp a j hj)⟩

theorem dual9 : Dual K9 J9 W9 Q9 := by
  have q : J9.all (fun j => decide (0 ≤ Q9 j)) = true := by decide
  have a : W9.all (fun w => decide (col K9 J9 Q9 w ≤ 0)) = true := by decide +kernel
  exact ⟨by decide, fun j hj => of_decide_eq_true (List.all_eq_true.mp q j hj),
    fun w hw => of_decide_eq_true (List.all_eq_true.mp a w hw)⟩

/-- At N=9, d=3, the optimal size is 256/6 = 128/3. -/
theorem exact9 : size W9 P9 = 256 ∧ P9 0 = 6 ∧ Primal K9 J9 W9 P9 ∧
    ∀ X, Primal K9 J9 W9 X → 3 * size W9 X ≤ 128 * X 0 := by
  have v : size W9 P9 = 256 := by decide
  have d : P9 0 = 6 := by decide
  have a := optimal K9 J9 W9 P9 Q9 primal9 dual9 (by decide) (by decide +kernel)
  refine ⟨v, d, a.1, fun X x => ?_⟩
  have bx := a.2 X x
  rw [d, v] at bx
  omega

#print axioms primal9
#print axioms dual9
#print axioms exact9

end LP201
