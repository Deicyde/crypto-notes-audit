import Std
import Shared.ProofSystems.ParityResolution.Basic

/-!
Finite counting lemmas for the satisfiable side of NearlyQuadratic.
The first calculation uses one ordered support. The later statements
are deterministic inequalities for an arbitrary bipartite solution graph.
-/
namespace Pairs174
open ProofSystems

abbrev Bits := Bool × Bool × Bool

def signs : List Bits :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
   (true,false,false), (true,false,true), (true,true,false), (true,true,true)]

def hit (x s : Bits) : Bool := ((x.1 == s.1) || (x.2.1 == s.2.1) || (x.2.2 == s.2.2))

theorem semantics {V : Type} (x : V → Bool) (a b c : V) (s : Bits) :
    hit (x a,x b,x c) s = true ↔ Clause.Holds [(a,s.1),(b,s.2.1),(c,s.2.2)] x := by
  simp [hit, or_assoc]

theorem one (x : Bits) : (signs.filter (hit x)).length = 7 := by
  obtain ⟨a,b,c⟩ := x
  cases a <;> cases b <;> cases c <;> decide

theorem both (x y : Bits) :
    (signs.filter (fun s => hit x s && hit y s)).length = if x = y then 7 else 6 := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨u,v,w⟩ := y
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> decide

theorem square (a b : Nat) : 4 * (a * b) ≤ (a+b) * (a+b) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm c a]
    omega
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm c b]
    omega

/-- The z solutions split into two classes by parity of Hamming weight.
    Among unordered distinct pairs, e are adjacent and f are further apart. -/
structure Counts (z e f : Nat) : Prop where
  total : z*z = z + 2*(e+f)
  bipartite : ∃ a b : Nat, z = a+b ∧ e ≤ a*b

variable {z e f : Nat}

theorem balanced (g : Counts z e f) : 2*e ≤ z + 2*f := by
  obtain ⟨a,b,h,cap⟩ := g.bipartite
  have hpair := square a b
  rw [← h, g.total] at hpair
  omega

def has (z : Nat) := if z = 0 then 0 else 1
def singleton (z : Nat) := if z = 1 then 1 else 0
def edge (z e : Nat) := if z = 2 ∧ e = 1 then 1 else 0

theorem correction (g : Counts z e f) :
    z ≤ has z + e + f ∧ has z + e ≤ z + f := by
  have h := g.total
  have b := balanced g
  by_cases hz : z = 0
  · subst z
    simp [has]
    omega
  by_cases h1 : z = 1
  · subst z
    simp [has]
    omega
  by_cases h2 : z = 2
  · subst z
    simp [has]
    omega
  have ge : 3*z ≤ z*z := Nat.mul_le_mul_right _ (by omega)
  simp only [has, hz, ↓reduceIte]
  omega

theorem several (g : Counts z e f) (many : 3 ≤ z) :
    1 ≤ f ∧ e ≤ 2*f ∧ z ≤ 3*f := by
  have b := balanced g
  have h := g.total
  by_cases three : z = 3
  · subst z
    omega
  have ge : 4*z ≤ z*z := Nat.mul_le_mul_right _ (by omega)
  omega

theorem adjacent (g : Counts z e f) :
    edge z e ≤ e ∧ e ≤ edge z e + 2*f ∧
      singleton z + edge z e ≤ has z ∧ has z ≤ singleton z + edge z e + f := by
  have h := g.total
  by_cases h3 : 3 ≤ z
  · obtain ⟨pos,le,_⟩ := several g h3
    simp [edge, singleton, has, show z ≠ 2 by omega, show z ≠ 1 by omega, show z ≠ 0 by omega]
    omega
  have zcases : z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases zcases with rfl | rfl | rfl <;> by_cases he : e = 1 <;> simp [edge, singleton, has, he] <;> omega

/-- The only solution set counted by the face indicator is a complete square.
    For all other sets the old error bound still applies. -/
theorem square_correction (g : Counts z e f) (s : Nat) (hs : s = 0 ∨ (s = 1 ∧ z = 4 ∧ e = 4 ∧ f = 2)) :
    2*s ≤ f ∧ z + s + 2*s ≤ has z + e + f ∧ has z + e + 2*s ≤ z + s + f := by
  rcases hs with rfl | ⟨rfl,rfl,rfl,rfl⟩
  · simpa using correction g
  · decide

/-- If two endpoints satisfy a clause but a common Hamming neighbor
does not, the support must contain both changed coordinates. -/
theorem diagonal {V : Type} {x y w : V → Bool} {i j : V} {C : Clause V}
    (left : ∀ v, v ≠ i → x v = w v) (right : ∀ v, v ≠ j → y v = w v)
    (hx : C.Holds x) (hy : C.Holds y) (bad : ¬C.Holds w) :
    i ∈ C.map Prod.fst ∧ j ∈ C.map Prod.fst := by
  have necessary (z : V → Bool) (r : V) (same : ∀ v, v ≠ r → z v = w v)
      (good : C.Holds z) : r ∈ C.map Prod.fst := by
    obtain ⟨l,h,e⟩ := good
    by_cases eq : l.1 = r
    · exact List.mem_map.mpr ⟨l,h,eq⟩
    · exact (bad ⟨l,h,(same _ eq).symm.trans e⟩).elim
  exact ⟨necessary x i left hx, necessary y j right hy⟩

#print axioms semantics
#print axioms one
#print axioms both
#print axioms square
#print axioms balanced
#print axioms correction
#print axioms several
#print axioms adjacent
#print axioms square_correction
#print axioms diagonal
end Pairs174
