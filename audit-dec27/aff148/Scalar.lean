import Pinned

noncomputable section
namespace Scalar148
open MvPolynomial
abbrev F := ZMod 5
abbrev Point := Fin 3 → Bool
def bit (a b c : Bool) : Point := fun i => if i = 0 then a else if i = 1 then b else c

def even {R : Type} [Add R] (f : Point → R) :=
  f (bit false false false) + f (bit true true false) +
  f (bit true false true) + f (bit false true true)

def odd {R : Type} [Add R] (f : Point → R) :=
  f (bit true false false) + f (bit false true false) +
  f (bit false false true) + f (bit true true true)

theorem missing (s : Fin 3 →₀ ℕ) (h : (s.sum fun _ e => e) ≤ 2) :
    s 0 = 0 ∨ s 1 = 0 ∨ s 2 = 0 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h
  omega

theorem oneTerm (s : Fin 3 →₀ ℕ) (a : F) (h : (s.sum fun _ e => e) ≤ 2) :
    let f := fun x : Point => eval (cubePoint x) (monomial s a)
    even f = odd f := by
  have ev (x : Point) : eval (cubePoint x) (monomial s a) =
      a * ((cubePoint x 0 : F) ^ s 0 * (cubePoint x 1 : F) ^ s 1 *
        (cubePoint x 2 : F) ^ s 2) := by
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [even,odd,ev]
  rcases missing s h with h0|h1|h2
  · simp [h0, cubePoint, bit, add_comm]
  · simp [h1, cubePoint, bit, add_comm, add_left_comm]
  · simp [h2, cubePoint, bit, add_comm, add_left_comm, add_assoc]

theorem balance (f : Point → F) (h : HasCubeDegreeLE f 2) : even f = odd f := by
  obtain ⟨p,hp,e⟩ := h
  have ex (x : Point) : f x = ∑ s ∈ p.support, eval (cubePoint x) (monomial s (p.coeff s)) := by
    rw [e, ← map_sum, ← as_sum]
  simp only [even, odd, ex, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s m => oneTerm s _ ((le_totalDegree m).trans hp)

theorem smallLift {u v : ℕ} (hu : u ≤ 4) (hv : v ≤ 4) (e : (u : F) = (v : F)) :
    u = v := by
  have aux := congrArg ZMod.val e
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (show u < 5 by omega),
    Nat.mod_eq_of_lt (show v < 5 by omega)] using aux

theorem exactCounts (f : Point → Bool) (h : HasCubeDegreeLE (fun x => ((f x).toNat : F)) 2) :
    even (fun x => (f x).toNat) = odd (fun x => (f x).toNat) := by
  have bound (x : Point) : (f x).toNat ≤ 1 := by cases f x <;> decide
  apply smallLift
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound _) (bound _)) (bound _)) (bound _)
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound _) (bound _)) (bound _)) (bound _)
  · simpa only [even, odd, Nat.cast_add] using balance _ h

def pairZ (f : Point → ℕ) (z : Bool) : ℤ :=
  (f (bit false false z) : ℤ) + f (bit true true z) - f (bit true false z) - f (bit false true z)

theorem pinned (f : Point → Bool) (h : HasCubeDegreeLE (fun x => ((f x).toNat : F)) 2) :
    pairZ (fun x => (f x).toNat) false = pairZ (fun x => (f x).toNat) true := by
  have hh := exactCounts _ h
  unfold even odd at hh
  unfold pairZ
  omega

#print axioms missing
#print axioms oneTerm
#print axioms balance
#print axioms smallLift
#print axioms exactCounts
#print axioms pinned
end Scalar148
