import Std

namespace Grid183

/-- Enumerate all sums of m independent choices from the same list.
The alphabet contains one entry for each ordered pair of digits. -/
def totals (xs : List Int) : Nat → List Int
  | 0 => [0]
  | m+1 => (totals xs m).flatMap (fun y => xs.map (fun x => y+x))

def energy (xs : List Int) := (xs.map (· ^ 2)).sum

theorem shift (xs : List Int) (a : Int) :
    energy (xs.map (fun x => a+x)) =
    xs.length * a^2 + 2*a*xs.sum + energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    simp only [energy, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ] at *
    grind

theorem combine (xs ys : List Int) (mean : xs.sum = 0) :
    let zs := ys.flatMap (fun y => xs.map (fun x => y+x))
    zs.length = ys.length * xs.length ∧
    energy zs = xs.length * energy ys + ys.length * energy xs := by
  induction ys with
  | nil => simp [energy]
  | cons y ys ih =>
    dsimp only at *
    have hh := shift xs y
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      energy, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Int.natCast_succ] at *
    grind

theorem secondMoment (xs : List Int) (mean : xs.sum = 0) (m : Nat) :
    let zs := totals xs m
    zs.length = xs.length ^ m ∧
    xs.length * energy zs = (m : Int) * zs.length * energy xs := by
  induction m with
  | zero => simp [totals, energy]
  | succ m ih =>
    have := combine xs (totals xs m) mean
    dsimp only at *
    simp only [totals, Nat.pow_succ, Int.natCast_succ]
    rw [this.1, this.2, Int.natCast_mul]
    constructor
    · rw [ih.1]
    · have g := congrArg (fun t : Int => t * xs.length) ih.2
      grind

#print axioms shift
#print axioms combine
#print axioms secondMoment
end Grid183
