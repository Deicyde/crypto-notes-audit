/-!
Replace the partial sums proof in Counterexamples/Wheel.lean.
This snippet is inserted in its namespace after boundary_wheel.
-/

variable [NeZero n] {m : ℕ}

/-- A realizable entry current, recorded modulo m. -/
def Carries (H : Multigraph (Bool ⊕ C) F) (m : ℕ) (t : ℤ) : Prop :=
  ∃ σ : F → ℤ, (∀ e, σ e = 1 ∨ σ e = -1) ∧
    (∀ c, (m : ℤ) ∣ H.boundary σ (.inr c)) ∧ (m : ℤ) ∣ H.boundary σ entry - t

theorem audit_turn (a : ZMod n → ℤ) : ∑ x, a (x + 1) = ∑ x, a x :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) a

/-- The entire wheel is equivalent to a finite cyclic sequence of feasible currents. -/
theorem audit_closed :
    (wheel n H).HasModuloOrientation m ↔
      ∃ a s : ZMod n → ℤ, (∀ x, Carries H m (a x)) ∧
        (∀ x, s x = 1 ∨ s x = -1) ∧ ∀ x, (m : ℤ) ∣ a (x + 1) - a x - s x := by
  rw [Multigraph.hasModuloOrientation_iff]
  constructor
  · rintro ⟨σ, unit, balanced⟩
    let out (x : ZMod n) := H.boundary (fun e => σ (.inr (x, e)))
    simp only [boundary_wheel, Fintype.sum_sum_type, Fintype.sum_bool] at balanced
    have inside (x c) : (m : ℤ) ∣ H.boundary (fun e => σ (.inr (x, e))) (.inr c) := by
      simpa [place, ite_and] using balanced (some (.inr (x, c)))
    refine ⟨fun x => out x entry, fun x => σ (.inl (x + 1)),
      fun x => ⟨_, fun _ => unit _, inside x, by simp [out]⟩, fun _ => unit _, fun x => ?_⟩
    have rimEq : (m : ℤ) ∣ -σ (.inl (x + 1)) + (out x exit + out (x + 1) entry) := by
      simpa [place, sum_add_distrib, out] using balanced (rim (x + 1))
    obtain ⟨z, hz⟩ := dvd_sub rimEq (dvd_entry_add_exit (inside x))
    exact ⟨z, by unfold out at *; linear_combination hz⟩
  · rintro ⟨a, s, can, unit, step⟩
    unfold Carries at can
    choose τ sign inside realizes using can
    let σ : ZMod n ⊕ ZMod n × F → ℤ := Sum.elim (fun x => s (x - 1)) (fun p => τ p.1 p.2)
    refine ⟨σ, ?_, ?_⟩
    · rintro (x | ⟨x, e⟩)
      · exact unit _
      · exact sign _ _
    intro v
    rw [boundary_wheel]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool]
    obtain _ | y | ⟨x, c⟩ := v
    · have total := dvd_sum (s := univ) fun x _ => step x
      rw [sum_sub_distrib, sum_sub_distrib, audit_turn, sub_self, zero_sub, dvd_neg] at total
      have back : ∑ x : ZMod n, s (x - 1) = ∑ x, s x :=
        Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) s
      simpa [place, σ, back] using total
    · obtain ⟨x, rfl⟩ : ∃ x : ZMod n, y = x + 1 := ⟨y - 1, by simp⟩
      have rimEq : (m : ℤ) ∣ -s x + (H.boundary (τ x) exit + H.boundary (τ (x + 1)) entry) := by
        obtain ⟨z, hz⟩ := dvd_add (dvd_sub (dvd_add (step x) (dvd_entry_add_exit (inside x)))
          (realizes x)) (realizes (x + 1))
        exact ⟨z, by linear_combination hz⟩
      simpa [place, σ, sum_add_distrib] using rimEq
    · simpa [place, σ, ite_and] using inside x c

/-- A missing residue lets us cut the cycle of residues and telescope in the integers. -/
theorem audit_missing {a s : ZMod n → ℤ} (pos : 0 < m) (unit : ∀ x, s x = 1 ∨ s x = -1)
    (step : ∀ x, (m : ℤ) ∣ a (x + 1) - a x - s x) (t : ℤ)
    (miss : ∀ x, ¬ (m : ℤ) ∣ a x - t) : ∑ x, s x = 0 := by
  let r (x : ZMod n) := (a x - t) % (m : ℤ)
  have range' (x) : 0 < r x ∧ r x < m := by
    have nn := Int.emod_nonneg (a x - t) (show (m : ℤ) ≠ 0 by omega)
    have nz := mt Int.dvd_of_emod_eq_zero (miss x)
    exact ⟨lt_of_le_of_ne nn (Ne.symm nz), Int.emod_lt_of_pos _ (by omega)⟩
  have eq (x) : s x = r (x + 1) - r x := by
    have dv : (m : ℤ) ∣ r (x + 1) - r x - s x := by
      obtain ⟨z, hz⟩ := step x
      refine ⟨z - (a (x + 1) - t) / m + (a x - t) / m, ?_⟩
      unfold r
      rw [Int.emod_def, Int.emod_def]
      linear_combination hz
    have := range' x
    have := range' (x + 1)
    have := unit x
    rcases lt_trichotomy (r (x + 1) - r x - s x) 0 with h | h | h
    · have := Int.le_of_dvd (neg_pos.2 h) (dvd_neg.2 dv)
      omega
    · omega
    · have := Int.le_of_dvd h dv
      omega
  rw [sum_congr rfl (fun x _ => eq x), sum_sub_distrib, audit_turn, sub_self]

/-- On an odd rim the total change is a nonzero multiple of the modulus. -/
theorem audit_odd {s a : ZMod n → ℤ} (odd : Odd n) (pos : 0 < m)
    (unit : ∀ x, s x = 1 ∨ s x = -1) (step : ∀ x, (m : ℤ) ∣ a (x + 1) - a x - s x) :
    Odd m ∧ m ≤ n ∧ ∑ x, s x ≠ 0 := by
  have parity := sum_signs_parity unit univ
  rw [card_univ, ZMod.card] at parity
  rw [Nat.odd_iff] at odd ⊢
  have total := dvd_sum (s := univ) fun x _ => step x
  rw [sum_sub_distrib, sum_sub_distrib, audit_turn, sub_self, zero_sub, dvd_neg] at total
  have upper : ∑ x, s x ≤ ∑ _ : ZMod n, (1 : ℤ) := sum_le_sum fun x _ => by have := unit x; omega
  have lower : ∑ _ : ZMod n, (-1 : ℤ) ≤ ∑ x, s x := sum_le_sum fun x _ => by have := unit x; omega
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at upper lower
  have not_even : ¬(2 : ℤ) ∣ (m : ℤ) := fun even => by have := dvd_trans even total; omega
  rcases lt_trichotomy (∑ x, s x) 0 with h | h | h
  · have := Int.le_of_dvd (neg_pos.2 h) (dvd_neg.2 total)
    omega
  · omega
  · have := Int.le_of_dvd h total
    omega

theorem audit_needed (odd : Odd n) (pos : 0 < m) (ok : (wheel n H).HasModuloOrientation m) :
    Odd m ∧ m ≤ n ∧ ∀ t, Carries H m t := by
  obtain ⟨a, s, can, unit, step⟩ := audit_closed.1 ok
  obtain ⟨om, le, nz⟩ := audit_odd odd pos unit step
  refine ⟨om, le, fun t => ?_⟩
  by_contra bad
  apply nz (audit_missing pos unit step t ?_)
  intro x hits
  obtain ⟨τ, sign, inside, represented⟩ := can x
  apply bad
  refine ⟨τ, sign, inside, ?_⟩
  simpa using dvd_add represented hits

theorem wheel_not_hasModuloOrientation (odd : Odd n) (pos : 0 < m) {t : ℤ} (blocks : CannotCarry H m t) :
    ¬(wheel n H).HasModuloOrientation m := by
  intro ok
  obtain ⟨τ, sign, inside, hit⟩ := (audit_needed odd pos ok).2.2 t
  exact blocks τ sign inside hit

/-- Glue one copy per step. Closure is required only modulo m. -/
theorem audit_glue (f : ℕ → ℤ) (all : ∀ j < n, Carries H m (f j))
    (unit : ∀ j < n, f (j + 1) - f j = 1 ∨ f (j + 1) - f j = -1)
    (close : (m : ℤ) ∣ f n - f 0) : (wheel n H).HasModuloOrientation m := by
  refine audit_closed.2 ⟨fun x => f x.val, fun x => f (x.val + 1) - f x.val,
    fun x => all _ (ZMod.val_lt x), fun x => unit _ (ZMod.val_lt x), fun x => ?_⟩
  have value : (x + 1).val = (x.val + 1) % n := by
    rw [← ZMod.val_natCast, Nat.cast_add_one, ZMod.natCast_zmod_val]
  change (m : ℤ) ∣ f (x + 1).val - f x.val - (f (x.val + 1) - f x.val)
  rw [value]
  rcases (Nat.succ_le_of_lt (ZMod.val_lt x)).eq_or_lt with e | lt
  · change x.val + 1 = n at e
    rw [e, Nat.mod_self]
    convert dvd_neg.2 close using 1
    ring
  · rw [Nat.mod_eq_of_lt lt, sub_self]
    exact dvd_zero _

/-- The sharp odd-rim criterion, including m=1 and n=1. -/
theorem audit_odd_iff (odd : Odd n) (pos : 0 < m) :
    (wheel n H).HasModuloOrientation m ↔ Odd m ∧ m ≤ n ∧ ∀ t, Carries H m t := by
  refine ⟨audit_needed odd pos, ?_⟩
  rintro ⟨om, le, all⟩
  -- Walk forward (n+m)/2 times, then back (n-m)/2 times.
  let f : ℕ → ℤ := fun j => if 2 * j ≤ n + m then j else (n : ℤ) + m - j
  rw [Nat.odd_iff] at odd om
  apply audit_glue f (fun j _ => all _)
  · intro j _
    simp only [f, Nat.cast_add, Nat.cast_one]
    split_ifs <;> omega
  · have endeq : f n - f 0 = (m : ℤ) := by unfold f; split_ifs <;> omega
    exact endeq ▸ dvd_refl _

theorem Carries.congr {v t : ℤ} (yes : Carries H m v) (eq : (m : ℤ) ∣ v - t) : Carries H m t := by
  obtain ⟨τ, sign, inside, realizes⟩ := yes
  exact ⟨τ, sign, inside, by simpa using dvd_add realizes eq⟩

/-- For an even rim, two neighboring residues suffice. -/
theorem audit_even_iff (even : Even n) :
    (wheel n H).HasModuloOrientation m ↔ ∃ t, Carries H m t ∧ Carries H m (t + 1) := by
  constructor
  · intro ok
    obtain ⟨a, s, can, unit, change⟩ := audit_closed.1 ok
    have h := change 0
    rw [zero_add] at h
    rcases unit 0 with e | e
    · refine ⟨a 0, can 0, (can 1).congr ?_⟩
      rwa [e, sub_sub] at h
    · refine ⟨a 1, can 1, (can 0).congr ?_⟩
      rw [e] at h
      convert dvd_neg.2 h using 1
      ring
  · rintro ⟨t, low, high⟩
    let f : ℕ → ℤ := fun j => t + (j % 2 : ℕ)
    apply audit_glue f
    · intro j _
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · simpa only [f, h, Nat.cast_zero, add_zero] using low
      · simpa only [f, h, Nat.cast_one] using high
    · intro j _
      unfold f
      omega
    · simp only [f, Nat.even_iff.1 even, Nat.zero_mod, sub_self, dvd_zero]
