import Std

namespace Weights213

/-- W j is the total weight of all positions of weights 1,...,p^(j-1).
The increment divided by p^j counts positions of weight p^j. -/
structure Valid (p a : Nat) (W : Nat → Nat) : Prop where
  empty : W 0 = 0
  steps : ∀ j, j < a → W j ≤ W (j+1) ∧ p^j ∣ W (j+1) - W j

def Enough (p a m : Nat) (W : Nat → Nat) : Prop :=
  ∀ j, j ≤ a → m*(p^j-1) ≤ W j

/-- A packing allocates one valid profile of total p^a-1 at a time.
Prefix addition is equivalent to addition of all occurrence counts. -/
inductive Packed (p a : Nat) : Nat → (Nat → Nat) → Prop
  | zero {W} : Valid p a W → Packed p a 0 W
  | cons {m W K R} : Valid p a W → Valid p a K → K a = p^a-1 →
      (∀ j, j ≤ a → W j = K j + R j) → Packed p a m R → Packed p a (m+1) W

variable {p a m : Nat} {W : Nat → Nat}

theorem full_prefix (pos : 0 < p) (valid : Valid p a W) (full : W a = p^a-1)
    (j : Nat) (hj : j ≤ a) : p^j-1 ≤ W j := by
  have back (d i : Nat) (endAt : i+d = a) : p^i ∣ W i+1 := by
    induction d generalizing i with
    | zero =>
      have hi : i = a := by omega
      rw [hi, full, Nat.sub_add_cancel (Nat.one_le_pow a p pos)]
      exact Nat.dvd_refl _
    | succ d ih =>
      have bigger := ih (i+1) (by omega)
      have here := Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ i)) bigger
      obtain ⟨le, div⟩ := valid.steps i (by omega)
      have eq : W (i+1)+1 - (W (i+1)-W i) = W i+1 := by omega
      rw [← eq]
      exact Nat.dvd_sub here div
  have h := Nat.le_of_dvd (Nat.succ_pos (W j)) (back (a-j) j (by omega))
  omega

theorem necessary (pos : 0 < p) (pack : Packed p a m W) : Enough p a m W := by
  induction pack with
  | zero _ => intro j _; rw [Nat.zero_mul]; exact Nat.zero_le _
  | @cons m W K R _ valid full eq _ ih =>
    intro j hj
    have one := full_prefix pos valid full j hj
    have rest := ih j hj
    rw [Nat.succ_mul, eq j hj]
    omega

/-- Reserve the fewest low-weight positions needed by one new part,
processing all denominations from large to small. -/
def reserve (p : Nat) (W : Nat → Nat) : Nat → Nat → Nat
  | j, 0 => p^j-1
  | j, d+1 => max (p^j-1) (reserve p W (j+1) d - (W (j+1)-W j))

def cut (p a : Nat) (W : Nat → Nat) (j : Nat) : Nat := reserve p W j (a-j)

theorem cut_step (p : Nat) (W : Nat → Nat) {j : Nat} (hj : j < a) :
    cut p a W j = max (p^j-1) (cut p a W (j+1) - (W (j+1)-W j)) := by
  unfold cut
  rw [show a-j = a-(j+1)+1 by omega, reserve]

theorem reserve_bounds (pos : 0 < p) (valid : Valid p a W)
    (stock : Enough p a (m+1) W) (d j : Nat) (endAt : j+d = a) :
    (p^j-1 ≤ reserve p W j d) ∧
    (reserve p W j d + m*(p^j-1) ≤ W j) ∧
    (p^j ∣ reserve p W j d + 1) := by
  induction d generalizing j with
  | zero =>
    have hj := stock j (by omega)
    rw [Nat.succ_mul] at hj
    rw [reserve, Nat.sub_add_cancel (Nat.one_le_pow j p pos)]
    exact ⟨Nat.le_refl _, by omega, Nat.dvd_refl _⟩
  | succ d ih =>
    obtain ⟨_, cap, div⟩ := ih (j+1) (by omega)
    have next : m*(p^j-1) ≤ m*(p^(j+1)-1) := Nat.mul_le_mul_left m (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right pos (Nat.le_succ j)) 1)
    have hj := stock j (by omega)
    rw [Nat.succ_mul] at hj
    rw [reserve]
    refine ⟨by omega, by omega, ?_⟩
    by_cases eq : reserve p W (j+1) d - (W (j+1)-W j) ≤ p^j-1
    · rw [Nat.max_eq_left eq, Nat.sub_add_cancel (Nat.one_le_pow j p pos)]
      exact Nat.dvd_refl _
    · have hd := Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ j)) div
      rw [Nat.max_eq_right (by omega)]
      rw [show reserve p W (j+1) d - (W (j+1)-W j) + 1 =
          reserve p W (j+1) d + 1 - (W (j+1)-W j) by omega]
      exact Nat.dvd_sub hd (valid.steps j (by omega)).2

theorem split (pos : 0 < p) (valid : Valid p a W) (stock : Enough p a (m+1) W) :
    ∃ K R, Valid p a K ∧ K a = p^a-1 ∧ (∀ j, j ≤ a → W j = K j+R j) ∧
      Valid p a R ∧ Enough p a m R := by
  let K := cut p a W
  let R := fun j => W j - K j
  have bound (j : Nat) (hj : j ≤ a) :
      p^j-1 ≤ K j ∧ K j + m*(p^j-1) ≤ W j ∧ p^j ∣ K j+1 :=
    reserve_bounds pos valid stock (a-j) j (by omega)
  have eq (j : Nat) (hj : j ≤ a) : W j = K j + R j := by
    have cap := (bound j hj).2.1
    unfold R
    omega
  have inc (j : Nat) (hj : j < a) :
      K j ≤ K (j+1) ∧ K (j+1)-K j ≤ W (j+1)-W j ∧ p^j ∣ K (j+1)-K j := by
    obtain ⟨low, _, hd⟩ := bound (j+1) hj
    have le : p^j ≤ p^(j+1) := Nat.pow_le_pow_right pos (Nat.le_succ j)
    have step : K j = max (p^j-1) (K (j+1) - (W (j+1)-W j)) := cut_step p W hj
    refine ⟨by omega, by omega, ?_⟩
    have upper := Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ j)) hd
    have lower := (bound j (by omega)).2.2
    rw [show K (j+1)-K j = K (j+1)+1-(K j+1) by omega]
    exact Nat.dvd_sub upper lower
  have zero := eq 0 (Nat.zero_le a)
  rw [valid.empty] at zero
  refine ⟨K, R, ⟨by omega, fun j hj => ⟨(inc j hj).1, (inc j hj).2.2⟩⟩, ?_, eq,
    ⟨by omega, ?_⟩, ?_⟩
  · unfold K cut
    rw [Nat.sub_self, reserve]
  · intro j hj
    obtain ⟨_, hd, div⟩ := inc j hj
    obtain ⟨le, dvd⟩ := valid.steps j hj
    have first := eq j (by omega)
    have second := eq (j+1) hj
    refine ⟨by omega, ?_⟩
    rw [show R (j+1)-R j = W (j+1)-W j - (K (j+1)-K j) by omega]
    exact Nat.dvd_sub dvd div
  · intro j hj
    have heq := eq j hj
    have cap := (bound j hj).2.1
    omega

theorem packing_iff (pos : 0 < p) (valid : Valid p a W) :
    Packed p a m W ↔ Enough p a m W := by
  refine ⟨necessary pos, ?_⟩
  intro stock
  induction m generalizing W with
  | zero => exact .zero valid
  | succ m ih =>
    obtain ⟨K, R, hk, full, eq, hr, plenty⟩ := split pos valid stock
    exact .cons valid hk full eq (ih hr plenty)

#print axioms full_prefix
#print axioms necessary
#print axioms cut_step
#print axioms reserve_bounds
#print axioms split
#print axioms packing_iff

end Weights213
