import Peak
namespace Audit140

/-- Sum of the majority sign over r unseen independent bits, after seeing sum z.
    A tie contributes zero. The lower bound uses odd total lengths. -/
def vote : Nat → Int → Int
  | 0, z => if z < 0 then -1 else if z = 0 then 0 else 1
  | r+1, z => vote r (z+1) + vote r (z-1)

def coeff (r : Nat) (k : Int) : Int := if k < 0 then 0 else bc r k.toNat

theorem pascal (r : Nat) (k : Int) : coeff (r+1) k = coeff r (k-1) + coeff r k := by
  by_cases neg : k < 0
  · simp [coeff,neg,show k-1 < 0 by omega]
  by_cases zero : k = 0
  · subst k; simp [coeff,edge]
  have hn : ¬k-1 < 0 := by omega
  have step : k.toNat = (k-1).toNat+1 := by omega
  simp only [coeff,neg,hn,ite_false]
  rw [step,bc,Int.natCast_add]

theorem vote_step (r : Nat) (z : Int) :
    vote r (z+1) - vote r z = coeff r (((r:Int)-z)/2) := by
  induction r generalizing z with
  | zero =>
    by_cases h : z < -1
    · have pos : 0 < (((0:Int)-z)/2).toNat := by omega
      obtain ⟨k,eq⟩ : ∃ k, (((0:Int)-z)/2).toNat = k+1 := ⟨_, (Nat.succ_pred_eq_of_pos pos).symm⟩
      simp only [vote,coeff,Int.natCast_zero,eq,bc]
      grind
    by_cases g : z > 0
    · have neg : ((0:Int)-z)/2 < 0 := by omega
      simp only [vote,coeff,Int.natCast_zero,neg,ite_true]
      grind
    rcases show z = -1 ∨ z = 0 by omega with e | e
    · subst z; decide
    · subst z; decide
  | succ r ih =>
    have eq : z+1-1 = z-1+1 := by omega
    rw [vote,vote,eq,pascal]
    have a := ih (z+1)
    have b := ih (z-1)
    rw [show ((r:Int)-(z+1))/2 = ((↑(r+1:Nat):Int)-z)/2-1 by omega] at a
    rw [show ((r:Int)-(z-1))/2 = ((↑(r+1:Nat):Int)-z)/2 by omega] at b
    omega

theorem vote_odd (r : Nat) (z : Int) : vote r (-z) = -vote r z := by
  induction r generalizing z with
  | zero => simp only [vote]; grind
  | succ r ih =>
    rw [vote,vote,show -z+1 = -(z-1) by omega,show -z-1 = -(z+1) by omega,ih,ih]
    omega

theorem vote_bound (r : Nat) (z : Int) : (vote r z).natAbs ≤ z.natAbs * bc r (r/2) := by
  have zero : vote r 0 = 0 := by
    have h := vote_odd r 0
    simp only [Int.neg_zero] at h
    omega
  have pos (n : Nat) : (vote r n).natAbs ≤ n * bc r (r/2) := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      have eq := vote_step r n
      let k : Int := ((r:Int)-n)/2
      have le : (coeff r k).natAbs ≤ bc r (r/2) := by
        unfold coeff
        split
        · simp
        · exact peak r k.toNat
      change vote r (n+1) - vote r n = coeff r k at eq
      rw [Int.natCast_succ,show vote r (n+1) = vote r n + coeff r k by omega,Nat.succ_mul]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih le)
  have h := pos z.natAbs
  rcases Int.natAbs_eq z with a | a
  · rwa [← a] at h
  · have e : vote r z = -vote r z.natAbs := (congrArg (vote r) a).trans (vote_odd r z.natAbs)
    rw [e,Int.natAbs_neg]
    exact h

/-- The largest possible sum of absolute conditional biases over the full
    transcript tree, with no denominators. -/
def advantage (r : Nat) : Nat → Int → Nat
  | 0, z => (vote r z).natAbs
  | d+1, z => advantage r d (z+1) + advantage r d (z-1)

theorem moment (z : Int) :
    (z+1).natAbs*(z+1).natAbs + (z-1).natAbs*(z-1).natAbs = 2*(z.natAbs*z.natAbs+1) := by
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul,Int.natAbs_mul_self']
  grind

theorem squares (x y : Nat) : (x+y)*(x+y) ≤ 2*(x*x+y*y) := by
  rcases Nat.le_total x y with l | r
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
    have eq : (x+(x+t))*(x+(x+t)) + t*t = 2*(x*x+(x+t)*(x+t)) := by grind
    omega
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le r
    have eq : (y+t+y)*(y+t+y) + t*t = 2*((y+t)*(y+t)+y*y) := by grind
    omega

theorem adv_bound (r d : Nat) (z : Int) :
    (r+1)*(advantage r d z * advantage r d z) ≤
    (2^r*2^r)*(2^d*2^d)*(d+z.natAbs*z.natAbs) := by
  induction d generalizing z with
  | zero =>
    rw [advantage]
    have bound := Nat.mul_le_mul_left (r+1) (Nat.mul_self_le_mul_self (vote_bound r z))
    have peak' := Nat.mul_le_mul_right (z.natAbs*z.natAbs) (peak_bound r)
    calc
      _ ≤ _ := bound
      _ = (r+1)*bc r (r/2)*bc r (r/2)*(z.natAbs*z.natAbs) := by grind
      _ ≤ _ := by simpa using peak'
  | succ d ih =>
    rw [advantage,Nat.pow_succ (n := 2) (m := d)]
    have add := Nat.add_le_add (ih (z+1)) (ih (z-1))
    let x := advantage r d (z+1)
    let y := advantage r d (z-1)
    calc
      _ ≤ (r+1)*(2*(x*x+y*y)) := Nat.mul_le_mul_left _ (squares x y)
      _ = 2*((r+1)*(x*x)+(r+1)*(y*y)) := by grind
      _ ≤ _ := Nat.mul_le_mul_left 2 add
      _ = _ := by
        rw [← Nat.mul_add]
        have eq : (d+(z+1).natAbs*(z+1).natAbs)+(d+(z-1).natAbs*(z-1).natAbs) =
            2*(d+1+z.natAbs*z.natAbs) := by have := moment z; omega
        rw [eq]
        grind

theorem lower (r d : Nat) (success : 2^r * 2^d ≤ 2*advantage r d 0) :
    r+d+1 ≤ 5*d := by
  have b := adv_bound r d 0
  simp only [Int.natAbs_zero,Nat.mul_zero,Nat.add_zero] at b
  have h := Nat.mul_le_mul_left (r+1) (Nat.mul_self_le_mul_self success)
  have p : 0 < 2^r * 2^d * (2^r * 2^d) := Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  suffices r+1 ≤ 4*d by omega
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = (r+1)*(2^r*2^d*(2^r*2^d)) := by grind
    _ ≤ _ := h
    _ = 4*((r+1)*(advantage r d 0 * advantage r d 0)) := by grind
    _ ≤ _ := Nat.mul_le_mul_left 4 b
    _ = _ := by grind

/-- Each length-d transcript may have its own predicted majority bit. -/
abbrev Answers : Nat → Type
  | 0 => Bool
  | d+1 => Answers d × Answers d

/-- Correct count minus incorrect count, with zero for ties. -/
def margin (r : Nat) : (d : Nat) → Answers d → Int → Int
  | 0, a, z => if a then vote r z else -vote r z
  | d+1, a, z => margin r d a.1 (z+1) + margin r d a.2 (z-1)

theorem margin_le (r d : Nat) (a : Answers d) (z : Int) :
    margin r d a z ≤ (advantage r d z : Int) := by
  induction d generalizing z with
  | zero =>
    rw [margin,advantage]
    have := Int.natAbs_eq (vote r z)
    split <;> omega
  | succ d ih =>
    rw [margin,advantage,Int.natCast_add]
    exact Int.add_le_add (ih a.1 _) (ih a.2 _)

theorem majority_cost (r d : Nat) (a : Answers d)
    (pass : ((2^r * 2^d : Nat) : Int) ≤ 2*margin r d a 0) : r+d+1 ≤ 5*d := by
  apply lower
  have := margin_le r d a 0
  omega

#print axioms margin_le
#print axioms majority_cost
#print axioms pascal
#print axioms vote_step
#print axioms vote_odd
#print axioms vote_bound
#print axioms moment
#print axioms squares
#print axioms adv_bound
#print axioms lower

end Audit140
