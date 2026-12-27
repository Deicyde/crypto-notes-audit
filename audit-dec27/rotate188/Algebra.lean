import Std

/- Finite, exact-rational checks of the identities used in the written
   reduction. There is no implementation of a Gaussian law in this file. -/
namespace Rotation188

variable {ι : Type}

/-- A dot product over a list of coordinates. -/
def dot (xs : List ι) (u v : ι → Rat) := (xs.map fun i => u i * v i).sum

def adjust (x v : ι → Rat) (a : Rat) := fun i => x i - a * v i

theorem expand (xs : List ι) (x y v : ι → Rat) (a b : Rat) :
    dot xs (adjust x v a) (adjust y v b) =
      dot xs x y - a * dot xs v y - b * dot xs x v + a*b*dot xs v v := by
  induction xs with
  | nil => simp [dot]; grind
  | cons i xs ih =>
    simp only [dot, List.map_cons, List.sum_cons, adjust] at *
    grind

/-- For w and e both unit, v := e - w has squared norm 2(1 - w₀)
    if the projection of w onto e is w₀. -/
theorem normDifference (xs : List ι) (e w : ι → Rat) (w₀ : Rat)
    (he : dot xs e e = 1) (hw : dot xs w w = 1)
    (h₁ : dot xs e w = w₀) (h₂ : dot xs w e = w₀) :
    dot xs (adjust e w 1) (adjust e w 1) = 2 * (1 - w₀) := by
  rw [expand, he, hw, h₁, h₂]
  grind

/-- The Householder update with scale t = 1/(1 - w₀) preserves
    arbitrary pairwise inner products, in particular those of basis rows. -/
theorem reflect (xs : List ι) (x y v : ι → Rat) (t : Rat)
    (h : t * dot xs v v = 2) :
    dot xs (adjust x v (t * dot xs x v)) (adjust y v (t * dot xs v y)) =
      dot xs x y := by
  rw [expand]
  have eq := congrArg (fun z => z * (t * dot xs x v * dot xs v y)) h
  grind

theorem firstColumn (xs : List ι) (e w v : ι → Rat) (w₀ t : Rat)
    (h : t * (1 - w₀) = 1) (a : dot xs e v = 1 - w₀)
    (diff : v = adjust e w 1) : adjust e v (t * dot xs e v) = w := by
  rw [a, h, diff]
  funext i
  simp only [adjust]
  grind

/-- Sum the products over all ordered tuples recursively. Repetitions
    are allowed, exactly as in the full array in Definition 1.2. -/
def contract (xs : List ι) (x u : ι → Rat) : Nat → Rat
  | 0 => 1
  | d+1 => (xs.map fun i => x i * u i * contract xs x u d).sum

theorem factor (xs : List ι) (x u : ι → Rat) (z : Rat) :
    (xs.map fun i => x i * u i * z).sum = dot xs x u * z := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    simp only [dot, List.map_cons, List.sum_cons] at *
    grind

theorem contractSignal (xs : List ι) (x u : ι → Rat) (d : Nat) :
    contract xs x u d = (dot xs x u)^d := by
  induction d with
  | zero => simp [contract]
  | succ d ih => rw [contract, factor, ih, Rat.pow_succ, Rat.mul_comm]

theorem contractVariance (xs : List ι) (u : ι → Rat) (unit : dot xs u u = 1)
    (d : Nat) : contract xs u u d = 1 := by
  rw [contractSignal, unit]
  induction d with
  | zero => rfl
  | succ d ih => rw [Rat.pow_succ, ih]; grind

#print axioms expand
#print axioms normDifference
#print axioms reflect
#print axioms firstColumn
#print axioms factor
#print axioms contractSignal
#print axioms contractVariance
end Rotation188
