open Classical

/-- One integer winding, reduced modulo every power of the characteristic. -/
structure AuditRing (S : Setting) where
  A : Finset S.F
  inside : S.d < A.card
  outside : Aᶜ.card = S.d + 1
  turns : S.H →* Multiplicative ℤ
  counts : ∀ a b, (turns (S.γ a b)).toAdd = if a ∈ A ∧ b ∈ A then 1 else 0

theorem exists_auditRing : Nonempty (AuditRing S) := by
  have big : 2 * S.d + 1 < Fintype.card S.F := by
    rw [S.card_F, d]
    have h : 5 ≤ S.h := by have := S.h_large; have := S.prime.out.two_le; omega
    nlinarith [Nat.mul_le_mul_left S.h h]
  have room : Fintype.card S.F - (S.d + 1) ≤ (Finset.univ.erase (0 : S.F)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨A, sub, size⟩ := Finset.exists_subset_card_eq room
  have zero : (0 : S.F) ∉ A := fun h => Finset.notMem_erase _ _ (sub h)
  obtain ⟨turns, values⟩ := exists_hom (S := S)
    (fun a b => Multiplicative.ofAdd (if a ∈ A ∧ b ∈ A then (1 : ℤ) else 0))
    (by rintro a b (rfl | rfl) <;> simp [zero])
  exact ⟨⟨A, by omega, by rw [Finset.card_compl]; omega, turns, fun a b => values a b⟩⟩

namespace AuditRing

variable {S : Setting} (R : AuditRing S)

def movement (j : ℕ) : S.H →* Multiplicative (ZMod (S.p ^ j)) :=
  (Int.castRingHom (ZMod (S.p ^ j))).toAddMonoidHom.toMultiplicative.comp R.turns

theorem movement_apply (j : ℕ) (g : S.H) :
    (R.movement j g).toAdd = ((R.turns g).toAdd : ZMod (S.p ^ j)) := rfl

theorem rectangles (j : ℕ) (a b : S.F) :
    (R.movement j (S.γ a b)).toAdd = if a ∈ R.A ∧ b ∈ R.A then 1 else 0 := by
  rw [movement_apply, R.counts]
  split <;> simp

abbrev cut (j : ℕ) : Subgroup S.H := (R.movement j).ker

theorem cut_index (j : ℕ) : (R.cut j).index = S.p ^ j := by
  letI : NeZero (S.p ^ j) := ⟨pow_ne_zero j S.prime.out.ne_zero⟩
  exact index_ring (R.rectangles j) R.inside

theorem power (j : ℕ) : HasPowerIndex S.p (R.cut j) := ⟨j, R.cut_index j⟩

theorem cut_mem (j : ℕ) (g : S.H) : g ∈ R.cut j ↔ (S.p : ℤ) ^ j ∣ (R.turns g).toAdd := by
  change R.movement j g = 1 ↔ _
  rw [← Multiplicative.toAdd.injective.eq_iff, movement_apply]
  change ((_ : ℤ) : ZMod (S.p ^ j)) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

theorem descending : Antitone R.cut := fun i j hij g h =>
  (R.cut_mem i g).2 ((pow_dvd_pow _ hij).trans ((R.cut_mem j g).1 h))

def chain (j : ℕ →o ℕ) : ResidualChain S.H :=
  letI localIndex : ∀ n, (R.cut (j n)).FiniteIndex := fun n => (R.power (j n)).finiteIndex
  S.congruenceChain.inf (fun n => R.cut (j n)) fun _ _ h => R.descending (j.monotone h)

theorem chain_power (j : ℕ →o ℕ) : (R.chain j).IsPChain S.p :=
  fun n => (S.isPChain_congruenceChain n).inf (R.power (j n))

theorem upper (j : ℕ →o ℕ) (n : ℕ) :
    normalizedNullity S.M ((R.chain j).term n) ≤ (((S.d + 1) ^ 2 : ℕ) : ℝ) / (R.cut (j n)).index := by
  letI : NeZero (S.p ^ (j n)) := ⟨pow_ne_zero _ S.prime.out.ne_zero⟩
  have out : S.d < R.Aᶜ.card := by rw [R.outside]; omega
  rw [R.cut_index]
  simpa only [R.outside] using normalizedNullity_le_of_ring (R.rectangles (j n)) R.inside out ((R.chain j).term n) inf_le_right

theorem lower (j : ℕ →o ℕ) (n : ℕ) :
    1 / ((R.cut (j n)).index : ℝ) ≤ normalizedNullity S.M ((R.chain j).term n) := by
  have many : (S.congruenceChain.term n).index ≤ nullity S.M (S.congruenceChain.term n) :=
    Nat.cast_le.1 ((one_le_div (index_cast_pos _)).1 (S.one_le_congruenceChain n))
  have lift := nullity_mono S.M (S.congruenceChain.term n) (N' := (R.chain j).term n) inf_le_left
  have index : ((R.chain j).term n).index ≤ nullity S.M ((R.chain j).term n) * (R.cut (j n)).index :=
    Subgroup.index_inf_le.trans (Nat.mul_le_mul (many.trans lift) le_rfl)
  have := (R.power (j n)).finiteIndex
  rw [normalizedNullity, div_le_div_iff₀ (index_cast_pos _) (index_cast_pos _), one_mul]
  exact_mod_cast index

theorem limit_bound :
    Tendsto (fun j => (((S.d + 1) ^ 2 : ℕ) : ℝ) / (R.cut j).index) atTop (𝓝 0) := by
  simp only [cut_index]
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt S.prime.out.one_lt))

theorem diagonal : HasLimit S.M (R.chain ⟨id, monotone_id⟩) 0 :=
  squeeze_zero (fun _ => normalizedNullity_nonneg _ _) (R.upper ⟨id, monotone_id⟩) R.limit_bound

theorem fixed (j : ℕ) : ∃ L, HasLimit S.M (R.chain ⟨fun _ => j, monotone_const⟩) L ∧
    0 < L ∧ L ≤ (((S.d + 1) ^ 2 : ℕ) : ℝ) / (R.cut j).index := by
  let jump : ℕ →o ℕ := ⟨fun _ => j, monotone_const⟩
  obtain ⟨L, h⟩ := (R.chain_power jump).exists_hasLimit S.M
  have := (R.power j).finiteIndex
  exact ⟨L, h, (one_div_pos.2 (index_cast_pos (R.cut j))).trans_le
    (ge_of_tendsto' h (R.lower jump)), le_of_tendsto' h (R.upper jump)⟩

end AuditRing
