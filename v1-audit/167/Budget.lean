import Std
namespace ExactLength

/-- After reserving the grid and one extra row and column, the remaining
rectangle has room to prescribe half the full matrix. -/
theorem room (a b q u : Nat) (rows : 8 * (a+1) ≤ q) (cols : 8 * (b+1) ≤ u) :
    q*u ≤ 2*((q-a-1)*(u-b-1)) := by
  have left : 3*q ≤ 4*(q-a-1) := by omega
  have right : 3*u ≤ 4*(u-b-1) := by omega
  have prod := Nat.mul_le_mul left right
  rw [show 3*q*(3*u) = 9*(q*u) by
        calc 3*q*(3*u) = 3*3*(q*u) := by ac_rfl
             _ = _ := rfl,
      show 4*(q-a-1)*(4*(u-b-1)) = 16*((q-a-1)*(u-b-1)) by
        calc 4*(q-a-1)*(4*(u-b-1)) = 4*4*((q-a-1)*(u-b-1)) := by ac_rfl
             _ = _ := rfl] at prod
  omega

/-- Prescribe the exact count by adding entries to a sparse matrix,
or by deleting entries from an almost full matrix. -/
theorem fill (j occupied holes full space : Nat)
    (enough : full ≤ 2*space) (low : occupied ≤ j) (high : j+holes ≤ full) :
    (2*j ≤ full ∧ ∃ f ≤ space, occupied+f = j) ∨
    (full < 2*j ∧ ∃ f ≤ space, j+holes+f = full) := by
  by_cases h : 2*j ≤ full
  · exact .inl ⟨h, j-occupied, by omega, by omega⟩
  · exact .inr ⟨by omega, full-j-holes, by omega, by omega⟩

/-- Adding the total to every row and imposing a zero total preserves
solvability. X and Y are the vectors on the old and auxiliary columns,
and z is the one free coordinate. No division is used. -/
theorem dense {G X Y I J : Type} (zero : G) (add : G → G → G)
    (left : ∀ g, add zero g = g) (adjust : ∀ g, ∃ z, add z g = zero)
    (base : X → I → G) (rhs : I → G) (other : Y → J → G)
    (passive : ∃ y, ∀ j, other y j = zero) (total : X → Y → G) :
    (∃ x y z, add z (total x y) = zero ∧
      (∀ i, add (add z (total x y)) (base x i) = rhs i) ∧
      (∀ j, add (add z (total x y)) (other y j) = zero)) ↔
    (∃ x, ∀ i, base x i = rhs i) := by
  constructor
  · rintro ⟨x,y,z,eq,h,_⟩
    exact ⟨x,fun i => by simpa only [eq,left] using h i⟩
  · rintro ⟨x,h⟩
    obtain ⟨y,e⟩ := passive
    obtain ⟨z,eq⟩ := adjust (total x y)
    exact ⟨x,y,z,eq,fun i => by rw [eq,left,h], fun j => by rw [eq,left,e]⟩

/-- The maximum true count at size s is at most (s+1)^2/4. -/
theorem maxCount (q u j : Nat) (h : j ≤ q*u) :
    4*(q+j) ≤ (q+u+1)^2 := by
  have sq : 4*(q*(u+1)) ≤ (q+(u+1))^2 := by
    have am (x y : Nat) (hy : x ≤ y) : 4*(x*y) ≤ (x+y)^2 := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hy
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
      rw [Nat.mul_comm d x]
      omega
    rcases Nat.le_total q (u+1) with e | e
    · exact am q (u+1) e
    · rw [Nat.add_comm q _,Nat.mul_comm q _]
      exact am _ _ e
  rw [Nat.add_assoc]
  rw [Nat.mul_add, Nat.mul_one] at sq
  omega

def bits (p s d : Nat) := 2*s+3+2*d+
  p*(p+7+s*(7+s))+(p-1)*(p+8+s^2*(12+2*s))

/-- No valid length in one size band reaches the start of the next. -/
theorem disjoint (p s d : Nat) (hp : 1 < p) (hd : 4*d ≤ (s+1)^2) :
    bits p s d < bits p (s+1) 0 := by
  have mono : p*(p+7+s*(7+s)) ≤ p*(p+7+(s+1)*(7+(s+1))) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.le_succ s) (by omega)) _)
  have h : s^2*(12+2*s) ≤ (s+1)^2*(12+2*s) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ s) 2)
  have gap : 2*d+(p+8+s^2*(12+2*s)) ≤ p+8+(s+1)^2*(12+2*(s+1)) := by
    rw [show 12+2*(s+1) = (12+2*s)+2 by omega, Nat.mul_add ((s+1)^2)]
    omega
  have gap' := Nat.mul_le_mul_left (p-1) gap
  rw [Nat.mul_add (p-1)] at gap'
  have aux : 2*d ≤ (p-1)*(2*d) :=
    by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*d) (show 1 ≤ p-1 by omega)
  unfold bits
  omega

#print axioms maxCount
#print axioms disjoint
#print axioms room
#print axioms fill
#print axioms dense
end ExactLength
