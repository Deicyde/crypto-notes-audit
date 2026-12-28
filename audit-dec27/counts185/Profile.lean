import Degree

namespace Counts185

/-- f counts (nonzero scalar, block triple) successes of the zero-trace
    condition for the vanishing slot. The equality clears all denominators
    in the correction rate for the other seven tests and the vanishing test. -/
structure Profile (q M u R f : Nat) : Prop where
  scale_pos : 0 < M
  total_pos : 0 < R
  power : ∃ j : Nat, q = 4^j
  cap : f < 6*R
  count : 8*u*(q*R) = 4*M*(q*R) + (4*R+f)*M

variable {q M u R f q' M' u' R' f' : Nat}

theorem cap_of_distance (hq : 0 < q) (hR : 0 < R) (h : q*f ≤ 6*(q-1)*R) : f < 6*R := by
  have strict := Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hq (by decide : 0 < 1)) hR
  rw [Nat.mul_assoc] at h
  apply Nat.lt_of_mul_lt_mul_left (a := q)
  rw [Nat.mul_left_comm q 6 R]
  omega

theorem cap_of_three (hq : 0 < q) (h : f ≤ 3*(q-1)*q^8) : f < 6*q^9 := by
  have eq : q*q^8 = q^9 := by rw [Nat.mul_comm,←Nat.pow_succ]
  have le := Nat.mul_le_mul_right (q^8) (Nat.sub_le q 1)
  rw [eq] at le
  have pos : 0 < q^9 := Nat.pow_pos hq
  rw [Nat.mul_assoc] at h
  omega

theorem formal_small (hq : 43 ≤ q) (h : 2*f ≤ (q-1)*(q^7+42*q^6)) : f < (q-1)*q^7 := by
  have lt : 42*q^6 < q^7 := by
    have a := Nat.mul_lt_mul_of_pos_right (show 42 < q by omega)
      (Nat.pow_pos (n := 6) (show 0 < q by omega))
    rw [Nat.mul_comm q,←Nat.pow_succ] at a
    exact a
  have := Nat.mul_lt_mul_of_pos_left lt (show 0 < q-1 by omega)
  rw [Nat.mul_add] at h
  omega

theorem band (h : Profile q M u R f) :
    4*M ≤ (8*u-4*M)*q ∧ (8*u-4*M)*q < 10*M := by
  have eq : (8*u-4*M)*q*R = 4*M*R + f*M := by
    rw [Nat.mul_assoc, Nat.sub_mul, h.count, Nat.add_sub_cancel_left, Nat.add_mul,
      Nat.mul_right_comm 4 (R) M]
  have pos := h.total_pos
  constructor
  · apply Nat.le_of_mul_le_mul_right _ pos
    rw [eq]
    omega
  · have lt := Nat.mul_lt_mul_of_pos_right h.cap h.scale_pos
    rw [Nat.mul_right_comm 6 R M] at lt
    apply Nat.lt_of_mul_lt_mul_right (a := R)
    rw [eq]
    rw [Nat.mul_assoc 6] at lt
    rw [Nat.mul_assoc 4, Nat.mul_assoc 10]
    omega

theorem scale_profile (h : Profile q M u R f) {a : Nat} (ha : 0 < a) :
    Profile q (M*a) (u*a) R f := by
  refine ⟨Nat.mul_pos h.scale_pos ha,h.total_pos,h.power,h.cap,?_⟩
  calc
    _ = 8*u*(q*R)*a := by ac_rfl
    _ = _ := by
      rw [h.count,Nat.add_mul]
      congr 1 <;> ac_rfl

theorem same_parameters (h : Profile q M u R f) (g : Profile q' M u R' f') :
    q = q' ∧ (R = R' → f = f') := by
  have low := band h
  have high := band g
  have same : q = q' := by
    obtain ⟨i,hi⟩ := h.power
    obtain ⟨j,hj⟩ := g.power
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have le : q*4 ≤ q' := by
        rw [hi,hj,←Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) lt
      have := Nat.mul_le_mul_left (8*u-4*M) le
      rw [←Nat.mul_assoc] at this
      omega
    · rw [hi,hj,eq]
    · have le : q'*4 ≤ q := by
        rw [hi,hj,←Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) gt
      have := Nat.mul_le_mul_left (8*u-4*M) le
      rw [←Nat.mul_assoc] at this
      omega
  refine ⟨same, ?_⟩
  intro sameR
  subst q'
  subst R'
  have eq := Nat.add_left_cancel (h.count.symm.trans g.count)
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right h.scale_pos eq)

/-- Cross multiplication of the ratio of the two degree counts. -/
def sameRatio (M u M' u' : Nat) := long M u * middle M' = long M' u' * middle M

theorem same_scaled (r : sameRatio M u M' u') : u*M' = u'*M := by
  have eq : (2805*M+u)*M' = (2805*M'+u')*M := by
    apply Nat.eq_of_mul_eq_mul_left (n := 390*510) (by decide)
    rw [Nat.mul_left_comm (390*510) _ M',Nat.mul_left_comm (390*510) _ M]
    exact r
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2805,Nat.mul_assoc 2805,Nat.mul_comm M M'] at eq
  exact Nat.add_left_cancel eq

theorem identify (h : Profile q M u R f) (g : Profile q' M' u' R' f') (r : sameRatio M u M' u') :
    q = q' ∧ (R = R' → f = f') := by
  have t := scale_profile h g.scale_pos
  rw [same_scaled r,Nat.mul_comm M M'] at t
  exact same_parameters t (scale_profile g h.scale_pos)

theorem separate (h : Profile q M u (q^9) f) (g : Profile q' M' u' (q'^9) f')
    (pp : (q-1)*q^7 ≤ f) (large : 43 ≤ q')
    (lean : 2*f' ≤ (q'-1)*(q'^7+42*q'^6)) : ¬sameRatio M u M' u' := by
  intro r
  obtain ⟨eq,eq'⟩ := identify h g r
  subst q'
  have ef := eq' rfl
  subst f'
  exact Nat.not_lt_of_le pp (formal_small large lean)

theorem grouped_separate (h : Profile q M u R f) (hq : 10 ≤ q) (hm : 0 < M')
    (hg : 5*M' ≤ 8*u') : ¬sameRatio M u M' u' := by
  intro r
  have hi := (band (scale_profile h hm)).2
  rw [same_scaled r,Nat.mul_comm M M'] at hi
  have scaled := Nat.mul_le_mul_right M hg
  rw [Nat.mul_assoc,Nat.mul_assoc] at scaled
  have bottom : M'*M ≤ 8*(u'*M) - 4*(M'*M) := by omega
  have := Nat.mul_le_mul bottom hq
  rw [Nat.mul_comm (M'*M) 10] at this
  exact Nat.not_lt_of_le this hi

#print axioms cap_of_distance
#print axioms cap_of_three
#print axioms formal_small
#print axioms band
#print axioms scale_profile
#print axioms same_parameters
#print axioms same_scaled
#print axioms identify
#print axioms separate
#print axioms grouped_separate

end Counts185
