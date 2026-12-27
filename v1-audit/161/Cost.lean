-- Compare a polynomial at n and the proposed cutoff b.
def Scaled (b n x v d : Nat) := x * b^d ≤ v * n^d
variable {b n x v y w d e : Nat}

theorem liftDegree (bn : b ≤ n) (de : d ≤ e) (h : Scaled b n x v d) :
    Scaled b n x v e := by
  unfold Scaled at *
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le de
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left bn a)

theorem plus (bn : b ≤ n) (h : Scaled b n x v d) (g : Scaled b n y w e) :
    Scaled b n (x+y) (v+w) (max d e) := by
  unfold Scaled
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (liftDegree bn (Nat.le_max_left d e) h)
    (liftDegree bn (Nat.le_max_right d e) g)

theorem times (h : Scaled b n x v d) (g : Scaled b n y w e) :
    Scaled b n (x*y) (v*w) (d+e) := by
  unfold Scaled
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_mul_mul_comm x y, Nat.mul_mul_mul_comm v w]
  exact Nat.mul_le_mul h g

theorem atInput (b n : Nat) : Scaled b n n b 1 := by
  simp [Scaled,Nat.mul_comm]

theorem constTerm (b n a : Nat) : Scaled b n a a 0 := by simp [Scaled]

theorem estimate (bn : b ≤ n) : Scaled b n (cost n) (cost b) 8 := by
  have z := atInput b n
  have c := constTerm b n
  have f := times (c 9) z
  have r := times (c 5) z
  have t := times (times (c 8) z) (times (times (c 2) r) z)
  have g := plus bn (c 1) (times z t)
  have u := plus bn f (plus bn f (plus bn g (c 1)))
  have q := plus bn (times g f) (times t u)
  have l := times r (times (c 4) (plus bn r (c 2)))
  have s := times f (plus bn (c 1) (times t (times l (times (plus bn l (c 1)) (c 2)))))
  exact plus bn (plus bn (times z q) (times (plus bn (times z t) (c 2)) (times (c 2) f))) s

theorem cutoff (n : Nat) (hn : 14406401 ≤ n) : cost n ≤ n^9 := by
  have atB : cost 14406401 ≤ 14406401^9 := by decide
  have h := estimate hn
  unfold Scaled at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 14406401^8 by decide)
  refine Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_right _ atB) ?_)
  rw [Nat.pow_succ 14406401 8, Nat.pow_succ n 8]
  calc
    _ = (n^8 * 14406401) * 14406401^8 := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)

theorem previous : 14406400^9 < cost 14406400 := by decide
#print axioms cutoff
#print axioms previous
end CheckCost
