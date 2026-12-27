import Rows

/-! Apply the allocation only to surplus outcomes. The original
list appears unchanged at the beginning of the new list. -/
namespace Fair184
variable {R : Type}

theorem surplus {N P u : Nat} (du : u ∣ N) (dv : u ∣ P) (lt : N < P) :
    u ≤ P - N := Nat.le_of_dvd (by omega) (Nat.dvd_sub dv du)

theorem surplus_room {x q B a : Nat} (mass : 8*q^2 ≤ x) (lists : B ≤ x^6)
    (space : 8*x^7 ≤ a) : (8*(q-1)) * (8*(q-1) * B) ≤ a := by
  have mono := Nat.mul_le_mul_left 8 (Nat.sub_le q 1)
  refine Nat.le_trans (Nat.mul_le_mul mono (Nat.mul_le_mul mono lists)) ?_
  refine Nat.le_trans ?_ space
  rw [← Nat.mul_assoc, Nat.mul_mul_mul_comm 8 q 8 q, ← Nat.pow_two q,
    Nat.mul_assoc 8 8, Nat.mul_assoc 8 (8*q^2), show x^7 = x*x^6 from Nat.pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ mass)

def before (D : Nat) (bs : List (Batch R)) (idle : List R) :=
  sample (fun b => D / b) bs D idle

def after (D a h z : Nat) (bs : List (Batch R)) (idle : List R) :=
  before D bs idle ++ sample (copies a h) bs z idle

theorem repeats {k l : Nat → Nat} (bs : List (Batch R))
    (kp : ∀ b ∈ bs, 0 < k b.width) (lp : ∀ b ∈ bs, 0 < l b.width) (r : R) :
    r ∈ together k bs ↔ r ∈ together l bs := by
  have describe (f : Nat → Nat) (pos : ∀ b ∈ bs, 0 < f b.width) :
      r ∈ together f bs ↔ ∃ b ∈ bs, r ∈ b.rows := by
    simp only [together, List.mem_flatMap, List.mem_flatten, List.mem_replicate]
    constructor
    · rintro ⟨b,hb,_,⟨_,rfl⟩,mem⟩
      exact ⟨b,hb,mem⟩
    · rintro ⟨b,hb,mem⟩
      exact ⟨b,hb,b.rows,⟨Nat.ne_of_gt (pos b hb),rfl⟩,mem⟩
  exact (describe k kp).trans (describe l lp).symm

theorem same_rows {D : Nat} (den : 0 < D) (a h z : Nat) (bs : List (Batch R))
    (valid : ∀ b ∈ bs, 0 < b.width ∧ b.width ∣ D) (idle : List R) (r : R) :
    r ∈ after D a h z bs idle ↔ r ∈ before D bs idle := by
  rw [after,List.mem_append]
  refine or_iff_left_of_imp ?_
  intro mem
  rw [sample,List.mem_append] at mem
  rw [before,sample,List.mem_append]
  rcases mem with part | pad
  · left
    exact (repeats (k := copies a h) (l := fun b => D/b) bs
      (fun _ _ => Nat.succ_pos _) (fun b hb =>
      Nat.div_pos (Nat.le_of_dvd den (valid b hb).2) (valid b hb).1) r).mp part
  · right
    obtain ⟨_,ht,m⟩ := List.mem_flatten.mp pad
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ht
    exact List.mem_flatten.mpr ⟨_,List.mem_replicate.mpr ⟨Nat.ne_of_gt den,rfl⟩,m⟩

theorem gain_batches {a h D : Nat} (hh : 0 < h) (f : R → Nat)
    (bs : List (Batch R)) (ok : ∀ b ∈ bs, 0 < b.width ∧ b.width ∣ D) :
    weight f (together (fun b => D/b) bs) * (a+1) ≤
      weight f (together (copies a h) bs) * (h*D) := by
  induction bs with
  | nil => simp [together,weight]
  | cons b bs ih =>
    simp only [first_weight, Nat.add_mul]
    refine Nat.add_le_add ?_ (ih fun c hc => ok c (by simp [hc]))
    obtain ⟨pos,dvd⟩ := ok b (by simp)
    have step : a+1 ≤ h*(copies a h b.width * b.width) := (round hh pos).1
    have better := Nat.mul_le_mul_left (D/b.width) step
    rw [Nat.mul_left_comm h (copies a h b.width) b.width,
        Nat.mul_left_comm (D/b.width) (copies a h b.width) (h*b.width),
        Nat.mul_left_comm (D/b.width) h b.width, Nat.div_mul_cancel dvd] at better
    rw [Nat.mul_comm (D/b.width) (weight f b.rows),
        Nat.mul_comm (copies a h b.width) (weight f b.rows),
        Nat.mul_assoc (weight f b.rows), Nat.mul_assoc (weight f b.rows)]
    exact Nat.mul_le_mul_left _ better

/-- In the application P = (h*D+a)*X. This gives p' ≥ p*(1+X/P)
for each fixed proof, after clearing denominators. -/
theorem retained_gain {a h D z : Nat} (hh : 0 < h) (f : R → Nat)
    (bs : List (Batch R)) (ok : ∀ b ∈ bs, 0 < b.width ∧ b.width ∣ D)
    (idle : List R) (passes : weight f idle = 0) :
    weight f (before D bs idle) * (h*D+a+1) ≤
    weight f (after D a h z bs idle) * (h*D) := by
  rw [after, add_weight, Nat.add_mul, Nat.add_assoc, Nat.mul_add]
  refine Nat.add_le_add_left ?_ _
  simp only [before,sample,add_weight,repeat_weight,passes,Nat.mul_zero,Nat.add_zero]
  exact gain_batches hh f bs ok

#print axioms surplus
#print axioms surplus_room
#print axioms repeats
#print axioms same_rows
#print axioms gain_batches
#print axioms retained_gain
end Fair184
