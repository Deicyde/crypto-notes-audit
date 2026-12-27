import Std

/-!
A support obstruction and an irreducible period-two example for Note 181.
Only Std is used. Matrices in the example have four explicitly summed terms.
The link to the dimension module and the classification are separate arguments.
-/
namespace Classes181

/-- Every nonzero contribution survives in the support of the product. -/
def NoLoss {I : Type} (R S T : I → I → Prop) : Prop :=
  ∀ i j k, R i j → S j k → T i k

/-- Two entries in one column start in different cyclic classes. If the
corresponding row of the second matrix is nonempty, the product cannot
both follow a permutation of the classes and preserve all contributions. -/
theorem mixed_column {I C : Type} (color : I → C) (step : C → C)
    (inj : ∀ a b, step a = step b → a = b)
    {R S T : I → I → Prop} (moves : ∀ i k, T i k → color k = step (color i))
    {i i' j : I} (left : R i j) (right : R i' j) (diff : color i ≠ color i')
    (row : ∃ k, S j k) : ¬ NoLoss R S T := by
  obtain ⟨k, hk⟩ := row
  intro pass
  have a := moves i k (pass i j k left hk)
  have b := moves i' k (pass i' j k right hk)
  exact diff (inj _ _ (a.symm.trans b))

/-- If a high power U is supported within classes, has nonzero diagonal
and satisfies U R = U, then each column of R has a same-class entry.
Only the support implication of the product equality is needed. -/
theorem same_class {I C : Type} (color : I → C) {U R : I → I → Prop}
    (within : ∀ i k, U i k → color i = color k)
    (diag : ∀ i, U i i)
    (factor : ∀ i k, U i k → ∃ j, U i j ∧ R j k) (k : I) :
    ∃ j, R j k ∧ color j = color k := by
  obtain ⟨j,h,c⟩ := factor k k (diag k)
  exact ⟨j,c,(within k j h).symm⟩

abbrev V := Fin 4
abbrev Mat := V → V → Int

def mul (X Y : Mat) : Mat := fun i j =>
  X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j + X i 3 * Y 3 j

def scale (c : Int) (X : Mat) : Mat := fun i j => c * X i j
def I : Mat := fun i j => if i = j then 1 else 0
def side (i : V) : Bool := decide (i.val < 2)
def step (b x : Bool) : Bool := if b then !x else x
def pattern (b : Bool) : Mat := fun i j => if side j = step b (side i) then 1 else 0
def A := pattern true

/-- R = [[I,H],[0,I]] with H = [[1,-1],[-1,1]]. -/
def R : Mat := fun i j => if i = j then 1 else if side i && !side j then
  (if (i.val + j.val) % 2 = 0 then 1 else -1) else 0

def power : Nat → Mat
  | 0 => I
  | n+1 => mul (power n) A

def flip : Nat → Bool
  | 0 => false
  | n+1 => !(flip n)

def supp (X : Mat) (i j : V) : Prop := X i j ≠ 0
def orderClosed (X : Mat) : Prop := ∀ i j k, supp X i j → supp X j k → supp X i k

/-- Same tests as ShiftConjugacy.Signs.Definitions, with explicit mul. -/
def Filtered (X Y : Mat) : Prop :=
  (NoLoss (supp X) (supp Y) (supp (mul X Y)) ∧ orderClosed (mul X Y)) ∧
  (NoLoss (supp Y) (supp X) (supp (mul Y X)) ∧ orderClosed (mul Y X))

def Pair (X Y : Mat) (l : Nat) : Prop :=
  mul A X = mul X A ∧ mul A Y = mul Y A ∧ mul X Y = power l ∧ mul Y X = power l

theorem connected : ∀ i j : V, A i j = 1 ∨ mul A A i j = 2 := by decide

/-- The equality R A = A kills the difference R − I after one step. -/
theorem identity_after_one : mul R A = A ∧ mul A R = A := by
  constructor
  · exact funext fun i => funext fun j => (show ∀ i j, mul R A i j = A i j by decide) i j
  · exact funext fun i => funext fun j => (show ∀ i j, mul A R i j = A i j by decide) i j

private theorem scale_left (c : Int) (X Y : Mat) :
    mul (scale c X) Y = scale c (mul X Y) := by
  funext i j
  simp only [mul, scale, Int.mul_assoc, Int.mul_add]

private theorem scale_right (c : Int) (X Y : Mat) :
    mul X (scale c Y) = scale c (mul X Y) := by
  funext i j
  simp only [mul, scale, Int.mul_left_comm (X i _) c, Int.mul_add]

theorem power_formula (n : Nat) : power (n+1) = scale (2^n) (pattern (flip (n+1))) := by
  induction n with
  | zero =>
    exact funext fun i => funext fun j =>
      (show ∀ i j, power 1 i j = scale (2^0) (pattern (flip 1)) i j by decide) i j
  | succ n ih =>
    rw [power, ih, scale_left, Int.pow_succ]
    funext i j
    have tab : ∀ b i j, mul (pattern b) A i j = 2 * pattern (!b) i j := by decide
    simp only [scale, tab, Int.mul_assoc]
    rfl

theorem power_support (n : Nat) (i j : V) :
    supp (power (n+1)) i j ↔ side j = step (flip (n+1)) (side i) := by
  have pos : (0 : Int) < 2^n := Int.pow_pos (by decide)
  rw [power_formula, supp, scale, pattern]
  split <;> simp_all <;> omega

theorem row_nonempty {n : Nat} {S : Mat} (eq : mul S R = power (n+1)) (i : V) :
    ∃ j, supp S i j := by
  obtain ⟨j,h⟩ := (show ∀ b i, ∃ j, side j = step b (side i) by decide) (flip (n+1)) i
  have nz := (power_support n i j).mpr h
  rw [← eq] at nz
  by_cases hex : ∃ j, supp S i j
  · exact hex
  · have zero (k : V) : S i k = 0 := by
      by_cases hk : S i k = 0
      · exact hk
      · exact False.elim (hex ⟨k,hk⟩)
    exact False.elim (nz (by simp [mul,zero]))

theorem rejected (n : Nat) (S : Mat) (h : Pair R S (n+1)) : ¬ Filtered R S := by
  intro ok
  have t := ok.1.1
  rw [h.2.2.1] at t
  exact mixed_column side (step (flip (n+1)))
    ((show ∀ b a c, step b a = step b c → a = c by decide) _)
    (fun i k => (power_support n i k).mp)
    (i := 0) (i' := 2) (j := 2) (R := supp R) (by unfold supp; decide)
    (by unfold supp; decide) (by decide) (row_nonempty h.2.2.2 2) t

theorem period_two : (∀ i, A i i = 0 ∧ mul A A i i = 2) ∧
    (∀ i j, A i j ≠ 0 → side i ≠ side j) := by decide

private theorem works {X : Mat} (comm : mul A X = mul X A)
    (h : ∀ b i j, mul X (pattern b) i j = pattern b i j ∧
      mul (pattern b) X i j = pattern b i j) (n : Nat) : Pair X (power (n+1)) (n+1) := by
  refine ⟨comm, ?_, ?_, ?_⟩
  · rw [power_formula, scale_right, scale_left]
    have eq : ∀ b i j, mul A (pattern b) i j = mul (pattern b) A i j := by decide
    exact congrArg (scale _) (funext fun i => funext fun j => eq _ i j)
  · rw [power_formula, scale_right]
    exact congrArg (scale _) (funext fun i => funext fun j => (h _ i j).1)
  · rw [power_formula, scale_left]
    exact congrArg (scale _) (funext fun i => funext fun j => (h _ i j).2)

theorem signed (n : Nat) : Pair R (power (n+1)) (n+1) :=
  works (identity_after_one.2.trans identity_after_one.1.symm) (by decide) n

theorem replacement (n : Nat) : Pair I (power (n+1)) (n+1) :=
  works (funext fun i => funext fun j =>
    (show ∀ i j, mul A I i j = mul I A i j by decide) i j) (by decide) n

private theorem flip_even (n : Nat) : flip (2*n+1+1) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : 2 * (n+1) + 1 + 1 = 2*n+1+1+1+1 := by omega
    rw [eq]
    change (!(!(flip (2*n+1+1)))) = false
    rw [ih]
    rfl

private theorem diagonal {i j : V} (h : supp I i j) : i = j := by
  by_cases he : i = j
  · exact he
  · exact False.elim (h (by simp [I,he]))

theorem accepted_even (n : Nat) : Filtered I (power (2*n+1+1)) := by
  have h := replacement (2*n+1)
  have e (i j : V) : supp (power (2*n+1+1)) i j ↔ side j = side i := by
    rw [power_support, flip_even]
    rfl
  have closed : orderClosed (power (2*n+1+1)) := by
    intro i j k a b
    exact (e i k).mpr (((e j k).mp b).trans ((e i j).mp a))
  rw [Filtered, h.2.2.1, h.2.2.2]
  refine ⟨⟨?_,closed⟩,⟨?_,closed⟩⟩
  · intro i j k a b
    obtain rfl := diagonal a
    exact b
  · intro i j k a b
    obtain rfl := diagonal b
    exact a

#print axioms mixed_column
#print axioms same_class
#print axioms connected
#print axioms period_two
#print axioms identity_after_one
#print axioms power_formula
#print axioms power_support
#print axioms row_nonempty
#print axioms rejected
#print axioms signed
#print axioms replacement
#print axioms accepted_even
end Classes181
