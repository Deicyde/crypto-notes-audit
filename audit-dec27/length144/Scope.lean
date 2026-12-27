import Schedules

namespace Length144

def cost (x s g t : Nat) :=
  2*x + eta x t + t + 2 + g * ceilQ (x+s+eta x t+2) (x-g)

/-- Natural-number transcription of all seven Admissible fields, allowing arbitrary γ. -/
structure Conditions (q m x e s g t A : Nat) : Prop where
  gates : q ≤ A
  slack : 2*g < x
  room : e*x + 2*s ≤ q
  seed : q * 2^(x+t+1) ≤ 2^m
  listSize : e * ceilQ q x * 2^t ≤ 2^g
  rank : rankRHS x s t ≤ e*(x-2*g)
  sets : (s+1) * 2^(e*x+s+2*(A-q)+1+cost x s g t+t) ≤ choose (q-(e*x+s)) s

theorem from_ready {n q m x e s t D : Nat} (h : Ready n q m x e s t D) :
    Conditions q m x e s (2*t) t (budget n) := by
  have eq : 2*(2*t) = 4*t := by omega
  exact ⟨h.gates, by rw [eq]; exact h.slack, h.room, h.seed, h.listSize,
    by rw [eq]; exact h.rank, h.sets⟩

theorem zeroColumn (n : Nat) : choose n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold choose at *; rw [coeff, ih, Nat.one_mul]

theorem forced {q m x e s g t A : Nat} (h : Conditions q m x e s g t A) :
    0 < q ∧ 0 < m ∧ 0 < x ∧ 0 < e ∧ 0 < s ∧ 0 < g ∧ 0 < A ∧ x ≤ m ∧ 0 < ceilQ q x := by
  have slack := h.slack
  have room := h.room
  have gates := h.gates
  have rank := h.rank
  unfold rankRHS at rank
  have he : 2 < e := by
    apply Nat.lt_of_not_ge
    intro hz
    have := Nat.mul_le_mul_right (x-2*g) hz
    omega
  have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega : 0 < e) (by omega : 0 < x))
    (Nat.le_trans (Nat.le_add_right _ _) room)
  have key := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans (Nat.le_mul_of_pos_left _ hq) h.seed)
  have hp : 0 < ceilQ q x := by
    have := ceil_spec (a := q) (b := x) (by omega)
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at this
    omega
  have hg : 0 < g := by
    have small := Nat.le_trans (Nat.le_mul_of_pos_right e hp)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) h.listSize)
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.pow_zero] at small
    omega
  have hs : 0 < s := by
    apply Nat.pos_of_ne_zero
    intro hz
    have small := h.sets
    rw [hz, zeroColumn, Nat.one_mul] at small
    exact (Nat.not_lt_of_ge small) (Nat.one_lt_pow (by omega) (by decide))
  omega

theorem lower_tau {q m x e s g t A u : Nat}
    (h : Conditions q m x e s g t A) (hu : u ≤ t) :
    Conditions q m x e s g u A := by
  have hEta : eta x u ≤ eta x t := by unfold eta; omega
  have slack := h.slack
  have cq : ceilQ (x+s+eta x u+2) (x-g) ≤ ceilQ (x+s+eta x t+2) (x-g) := by
    apply (ceil_le (by omega)).mpr
    exact Nat.le_trans (by omega : x+s+eta x u+2 ≤ x+s+eta x t+2) (ceil_spec (by omega))
  have hc : cost x s g u ≤ cost x s g t := by
    have := Nat.mul_le_mul_left g cq
    unfold cost
    omega
  refine ⟨h.gates, h.slack, h.room, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) h.seed
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu)) h.listSize
  · apply Nat.le_trans _ h.rank
    unfold rankRHS
    omega
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) h.sets

theorem zero_tau_possible (n : Nat) (hn : 14003000000000000 ≤ n) :
    ∃ q m x e s g, n = q+2*m ∧ Conditions q m x e s g 0 (budget n) := by
  have h := (lean_schedule n hn).1
  exact ⟨_, _, _, _, _, _, h.length, lower_tau (from_ready h) (Nat.zero_le _)⟩

#print axioms from_ready
#print axioms forced
#print axioms lower_tau
#print axioms zero_tau_possible

end Length144
