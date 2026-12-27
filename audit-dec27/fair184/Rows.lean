import Allocation

/-!
A list-of-rows implementation of the replacement sampler in the
Note 184 recheck. Weights can count either rejections or occurrences
of one address in one slot. D clears the original denominators.
-/
namespace Fair184
variable {R : Type}

structure Batch (R : Type) where
  width : Nat
  rows : List R

def weight (f : R → Nat) (L : List R) : Nat := (L.map f).sum

def together (k : Nat → Nat) (bs : List (Batch R)) : List R :=
  bs.flatMap fun b => (List.replicate (k b.width) b.rows).flatten

def sample (k : Nat → Nat) (bs : List (Batch R)) (filler : Nat) (idle : List R) :=
  together k bs ++ (List.replicate filler idle).flatten

theorem add_weight (f : R → Nat) (L M : List R) :
    weight f (L ++ M) = weight f L + weight f M := by
  simp [weight]

theorem repeat_weight (f : R → Nat) (L : List R) (n : Nat) :
    weight f (List.replicate n L).flatten = n * weight f L := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, add_weight, ih, Nat.succ_mul, Nat.add_comm]

theorem first_weight (f : R → Nat) (k : Nat → Nat) (b : Batch R) (bs : List (Batch R)) :
    weight f (together k (b :: bs)) =
      k b.width * weight f b.rows + weight f (together k bs) := by
  simp only [together, List.flatMap_cons, add_weight, repeat_weight]

/-- If each batch has b*d hits, then the number of hits in the
repeated list is d times the sum of the allocated units. -/
theorem slot_count (f : R → Nat) (k : Nat → Nat) (d : Nat) (bs : List (Batch R))
    (ok : ∀ b ∈ bs, weight f b.rows = b.width * d) :
    weight f (together k bs) = ((bs.map fun b => k b.width * b.width).sum) * d := by
  induction bs with
  | nil => simp [together,weight]
  | cons b bs ih =>
    rw [first_weight, ok b (by simp), ih (fun c hc => ok c (by simp [hc])),
      List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_assoc]

/-- Vary f to count all rows (d=X), or the rows querying a
particular address in a particular slot (d=1). -/
theorem balanced_sample (f : R → Nat) (d a h z : Nat)
    (bs : List (Batch R)) (idle : List R)
    (ok : ∀ b ∈ bs, weight f b.rows = b.width * d)
    (base : weight f idle = d)
    (allocated : ((bs.map Batch.width).map (units a h)).sum + z = a) :
    weight f (sample (copies a h) bs z idle) = a*d := by
  rw [sample, add_weight, repeat_weight, base, slot_count f _ d _ ok]
  rw [List.map_map] at allocated
  exact (Nat.add_mul _ _ _).symm.trans (congrArg (· * d) allocated)

/-- Compare rejection counts after multiplying through by the two
list lengths and cancelling the common number of addresses. -/
theorem compare_batches {h a D : Nat} (hh : 0 < h) (den : 0 < D) (f : R → Nat)
    (bs : List (Batch R)) (valid : ∀ b ∈ bs, 0 < b.width ∧ b.width ∣ D) :
    let old := weight f (together (fun b => D / b) bs)
    let fresh := weight f (together (copies a h) bs)
    (old = 0 ∧ fresh = 0) ∨ old*a < fresh*(h*D) := by
  induction bs with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨pos,dvd⟩ := valid b (by simp)
    have tail := ih (fun c hc => valid c (by simp [hc]))
    have part :
        (D / b.width * weight f b.rows = 0 ∧ copies a h b.width * weight f b.rows = 0) ∨
        (D / b.width * weight f b.rows)*a < (copies a h b.width * weight f b.rows)*(h*D) := by
      by_cases zero : weight f b.rows = 0
      · left; simp [zero]
      have bound := improves (a := a) hh pos (Nat.pos_of_ne_zero zero)
      have mult := Nat.mul_lt_mul_of_pos_left bound
        (Nat.div_pos (Nat.le_of_dvd den dvd) pos)
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (D / b.width) (weight f b.rows * copies a h b.width),
          Nat.mul_assoc (weight f b.rows * copies a h b.width), Nat.mul_left_comm (D / b.width) h b.width,
          Nat.div_mul_cancel dvd, Nat.mul_comm (weight f b.rows) (copies a h b.width)] at mult
      exact .inr mult
    dsimp only at tail ⊢
    rw [first_weight, first_weight, Nat.add_mul, Nat.add_mul]
    rcases part with ⟨hz,hz'⟩ | better
    · rw [hz,hz',Nat.zero_mul,Nat.zero_mul,Nat.zero_add,Nat.zero_add]
      simpa only [Nat.zero_add] using tail
    · right
      rcases tail with ⟨hz,hz'⟩ | more
      · rw [hz,hz',Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
        exact better
      · exact Nat.add_lt_add better more

theorem compare_samples {h a D : Nat} (hh : 0 < h) (den : 0 < D) (f : R → Nat)
    (bs : List (Batch R)) (valid : ∀ b ∈ bs, 0 < b.width ∧ b.width ∣ D)
    (z : Nat) (idle : List R) (passes : weight f idle = 0) :
    let old := weight f (sample (fun b => D / b) bs D idle)
    let fresh := weight f (sample (copies a h) bs z idle)
    (old = 0 ∧ fresh = 0) ∨ old*a < fresh*(h*D) := by
  dsimp only
  simp only [sample, add_weight, repeat_weight, passes, Nat.mul_zero, Nat.add_zero]
  exact compare_batches hh den f bs valid

#print axioms add_weight
#print axioms repeat_weight
#print axioms first_weight
#print axioms slot_count
#print axioms balanced_sample
#print axioms compare_batches
#print axioms compare_samples
end Fair184
