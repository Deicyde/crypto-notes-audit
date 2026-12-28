import Sampler

namespace Weak187
variable {Q q r a b c x y z : Nat}

/-- The large value in either of the first two edge classes,
given the residual coordinate j and the displayed small value x. -/
def value (q j x : Nat) := q*(j/q) + x

/-- An injection from two short residuals and a free pad
into full residual triples. -/
def pack (q x y : Nat) (p : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let s := value q p.1 x + value q p.2.1 y
  (p.1,p.2.1,value q s p.2.2)

theorem pack_injective (q x y : Nat) (p p' : Nat × Nat × Nat)
    (same : pack q x y p = pack q x y p') : p = p' := by
  rcases p with ⟨i,j,d⟩
  rcases p' with ⟨i',j',d'⟩
  simp only [pack, Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,h⟩ := same
  unfold value at h
  rw [Nat.add_left_cancel h]

theorem small_sum (hx : x < q) (hy : y < q) (hz : z < q)
    (ok : (x+y+z)%q = 0) :
    (value q a x + value q b y)%q = neg q z := by
  rw [← residue hx hz ok, Nat.add_mod (value q a x)]
  simp only [value, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem last (size : 2*r*q ≤ Q) (s : Nat) (hs : s < 2*r*q) (pad : c < q)
    (res : s%q = neg q z) :
    value q s c < Q ∧ (up Q q r (value q s c,z)).1 = neg Q s := by
  have less : value q s c < 2*r*q := block hs pad
  have eq : value q s c / q = s/q := by
    unfold value
    rw [Nat.mul_add_div (Nat.zero_lt_of_lt pad), Nat.div_eq_of_lt pad, Nat.add_zero]
  refine ⟨Nat.lt_of_lt_of_le less size,?_⟩
  simp only [up, swap, less, ite_true, eq, ← res, Nat.div_add_mod]

/-- Every packed residual triple is in range and realizes a zero
triangle after reversing the three samplers. -/
theorem successful (size : 2*r*q ≤ Q) (hx : x < q) (hy : y < q) (hz : z < q)
    (ok : (x+y+z)%q = 0) (ha : a < r*q) (hb : b < r*q) (pad : c < q) :
    let j := pack q x y (a,b,c)
    j.1 < Q ∧ j.2.1 < Q ∧ j.2.2 < Q ∧
    ((swap q r (j.1,x)).1 + (swap q r (j.2.1,y)).1 + (up Q q r (j.2.2,z)).1)%Q = 0 := by
  have fa : value q a x < r*q := block ha hx
  have fb : value q b y < r*q := block hb hy
  rw [Nat.mul_assoc] at size
  have hs : value q a x + value q b y < 2*r*q := by rw [Nat.mul_assoc]; omega
  have hQ := Nat.lt_of_lt_of_le hs (show 2*r*q ≤ Q by rw [Nat.mul_assoc]; assumption)
  have h := last (r := r) (Q := Q) (by rw [Nat.mul_assoc]; assumption)
    _ hs pad (small_sum hx hy hz ok)
  refine ⟨by simp only [pack]; omega,by simp only [pack]; omega,h.1,?_⟩
  simp only [pack,h.2]
  simpa only [swap,ha,hb,ite_true,value] using neg_zero hQ

theorem range (q Q : Nat) (pos : 0 < q) (enough : 2*q ≤ Q) :
    let R := Q/(2*q)
    2*R*q ≤ Q ∧ Q ≤ 4*(R*q) := by
  let r := Q/(2*q)
  have den : 0 < 2*q := by omega
  have a := Nat.mul_div_le Q (2*q)
  have b := Nat.lt_mul_div_succ Q den
  change 2*q*r ≤ Q at a
  change Q < 2*q*(r+1) at b
  rw [Nat.mul_succ] at b
  have large : 1 ≤ r := by
    apply Nat.le_of_not_lt
    intro h
    have : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    rw [this,Nat.mul_zero] at b
    omega
  have t := Nat.mul_le_mul_right q large
  change 2*r*q ≤ Q ∧ Q ≤ 4*(r*q)
  rw [Nat.mul_assoc]
  rw [Nat.mul_assoc,Nat.mul_comm q r] at a
  rw [Nat.mul_assoc,Nat.mul_comm q r] at b
  omega

/-- Divide by 16 Q³ to read the conditional lift probability q/(16 Q). -/
theorem lift_rate (span : Q ≤ 4*(r*q)) :
    q*Q^2 ≤ 16*((r*q)*(r*q)*q) := by
  have h := Nat.mul_le_mul_left q (Nat.mul_self_le_mul_self span)
  rw [Nat.pow_two]
  have eq : q*(4*(r*q)*(4*(r*q))) = 16*((r*q)*(r*q)*q) := by
    rw [show (16:Nat) = 4*4 by decide]; ac_rfl
  rw [eq] at h
  exact h

#print axioms pack_injective
#print axioms small_sum
#print axioms last
#print axioms successful
#print axioms range
#print axioms lift_rate
end Weak187
