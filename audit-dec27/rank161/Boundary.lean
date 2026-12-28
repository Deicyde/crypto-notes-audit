import Std

/- The degree convention in Referee/Exposing.lean:94 (CC0), using Nat
   notation. In one_more, g+1 denotes the positive paper parameter. -/
namespace FractionBoundary

def shrink (g d : Nat) : Nat := d - (d / g + 1)

theorem at_multiple (g : Nat) (pos : 0 < g) : shrink g g = g-2 := by
  simp [shrink,Nat.div_self pos]

theorem one_more (g d t s : Nat) (enough : (g+1+1)*t ≤ d) (actual : s ≤ d)
    (large : shrink (g+1+1) d < s) :
    (g+1)*t ≤ s ∧ ∀ k : Nat, (g+1)*k ≤ g*s → k ≤ shrink (g+1+1) d := by
  let q := d / (g+1+1)
  have hq : (g+1+1)*q ≤ d := Nat.mul_div_le _ _
  have qt : t ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < g+1+1)).mpr
    (by rw [Nat.mul_comm]; exact enough)
  have gt := Nat.mul_le_mul_left (g+1) qt
  rw [Nat.succ_mul] at hq
  change d - (q+1) < s at large
  refine ⟨by omega,fun k low => ?_⟩
  change k ≤ d - (q+1)
  have ku : (g+1)*k ≤ g*d := Nat.le_trans low (Nat.mul_le_mul_left _ actual)
  apply Nat.le_of_not_gt
  intro contrary
  have enoughK : d ≤ k + q := by omega
  have higher := Nat.mul_le_mul_left (g+1) enoughK
  rw [Nat.mul_add,Nat.succ_mul g d] at higher
  by_cases z : q = 0
  · rw [z,Nat.mul_zero] at higher
    omega
  · omega

/-- u denotes the product of all y bits except the first. -/
theorem paper (x y w u : Bool) :
    ((((w ^^ (x && y)) && u) ^^ (w && u))) = (x && (y && u)) := by
  cases x <;> cases y <;> cases w <;> cases u <;> rfl

abbrev Fn := List Bool → Bool

/-- Summing on the Boolean cube, one variable at a time. -/
def top : Nat → Fn → Bool
  | 0, f => f []
  | n+1, f => top n (fun a => f (false::a) ^^ f (true::a))

theorem lin (n : Nat) (f g : Fn) : top n (fun a => f a ^^ g a) = (top n f ^^ top n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [top,top,top,← ih]
    apply congrArg (top n)
    funext a
    cases f (false::a) <;> cases f (true::a) <;> cases g (false::a) <;> cases g (true::a) <;> rfl

theorem ext (n : Nat) (f g : Fn) (eq : ∀ a, a.length = n → f a = g a) :
    top n f = top n g := by
  induction n generalizing f g with
  | zero => exact eq [] rfl
  | succ n ih =>
    rw [top,top]
    apply ih
    intro a h
    rw [eq _ (by simp [h]), eq (true::a) (by simp [h])]

theorem unitProd (n : Nat) : top n (fun a => a.all id) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [top]
    exact (ext n _ (fun a => a.all id) (fun a _ => by simp)).trans ih

def misses (n i : Nat) (f : Fn) :=
  ∀ a b : List Bool, a.length = i → i + b.length + 1 = n →
    f (a ++ false::b) = f (a ++ true::b)

/-- Every monomial of degree strictly below n misses a coordinate.
    Sums of functions with that property include all these polynomials. -/
inductive Low (n : Nat) : Fn → Prop where
  | term {i f} : i < n → misses n i f → Low n f
  | add {f g} : Low n f → Low n g → Low n (fun a => f a ^^ g a)

theorem missing (n i : Nat) (f : Fn) (hi : i < n) (free : misses n i f) : top n f = false := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [top]
    cases i with
    | zero =>
      have same (a : List Bool) (h : a.length = n) : f (false::a) = f (true::a) :=
        free [] a rfl (by omega)
      let k : Fn := fun a => f (false::a)
      rw [ext n _ (fun a => k a ^^ k a) (fun a h => by rw [← same a h]),lin]
      simp
    | succ i =>
      apply ih i _ (by omega)
      intro a b len size
      dsimp only
      rw [show f (false :: (a ++ false::b)) = f (false :: (a ++ true::b)) from
        free (false::a) b (by simp [len]) (by omega)]
      rw [show f (true :: (a ++ false::b)) = f (true :: (a ++ true::b)) from
        free (true::a) b (by simp [len]) (by omega)]

theorem vanishes {n : Nat} {f : Fn} (h : Low n f) : top n f = false := by
  induction h with
  | term lt m => exact missing _ _ _ lt m
  | add _ _ h k => rw [lin,h,k]; rfl

/-- On y₁=1 and w=x the visible term has the same value for x=0 and x=1.
    No two residuals missing top degree can account for their difference. -/
theorem impossible {n : Nat} (V E₀ E₁ : Fn) (low₀ : Low n E₀) (low₁ : Low n E₁)
    (zero : ∀ a, a.length = n → (V a ^^ E₀ a) = false)
    (one : ∀ a, a.length = n → (V a ^^ E₁ a) = a.all id) : False := by
  have same (a : List Bool) (h : a.length = n) : (E₀ a ^^ E₁ a) = a.all id := by
    have first := zero a h
    rw [← one a h]
    cases e : V a <;> cases f : E₀ a <;> simp_all
  have contradiction := ext n _ _ same
  rw [lin, vanishes low₀,vanishes low₁,unitProd] at contradiction
  cases contradiction

end FractionBoundary

#print axioms FractionBoundary.at_multiple
#print axioms FractionBoundary.one_more
#print axioms FractionBoundary.paper
#print axioms FractionBoundary.unitProd
#print axioms FractionBoundary.missing
#print axioms FractionBoundary.vanishes
#print axioms FractionBoundary.impossible
