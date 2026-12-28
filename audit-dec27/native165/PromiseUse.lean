
/-- The assumed solver has no obligations outside the image or at short lengths. -/
def EventuallyOnImage : Prop :=
  ∃ (M : Machine) (F : ℕ → ℕ) (n₀ : ℕ), Small F ∧
    ∀ x : Input, n₀ ≤ x.length → FromEquations x →
      M.Outputs x.entries (verdict (x ∈ AutomatonReduction)) (F x.length)

theorem LongReduction.pullback {L : Language} (h : LongReduction L)
    (easy : EventuallyOnImage) : EventuallyEasy L := by
  obtain ⟨M', F, n₀, small, decides⟩ := easy
  obtain ⟨f, image, long, reduces, ⟨K, short⟩, listed⟩ := h
  obtain ⟨G, small, covers⟩ := Small.stretch small K
  let A := {x : Input // n₀ ≤ x.length}
  let z : A → Input := fun i => i.val
  have yes (i : A) := decides (f (z i)) (i.property.trans (long _)) (image _)
  obtain ⟨M,C,outputs⟩ := (decided_of_outputs (x := fun i => f (z i)) (T := fun i => G (z i).length) yes
    ((listed z).mono (.of_le fun i => (covers _).1)) (.of_le fun i => (covers _).2 _ (short _))).exists_machine
  refine ⟨M, fun n => C * 3 * G n, n₀, small.const_mul _, fun x large => ?_⟩
  rw [reduces x]
  have answer : M.Outputs x.entries (verdict (f x ∈ AutomatonReduction))
      (C * (G x.length + (scale x.entries).log2 + 1)) := outputs ⟨x,large⟩
  refine answer.mono ((Nat.mul_le_mul_left C ?_).trans_eq (mul_assoc ..).symm)
  rw [x.scale_eq]
  linarith [(covers x.length).1, x.length.log2_le_self, show 2 ≤ x.length from x.two_le]

theorem image_hard (h : HardWitness) : ¬ EventuallyOnImage :=
  let ⟨_,mem,hard⟩ := h
  fun easy => hard ((reduces_long mem).pullback easy)

def ImageWorst : Prop :=
  ∀ M : Machine, ∃ ε : ℝ, 0 < ε ∧ ∀ n₀ : ℕ, ∃ x : Input, n₀ ≤ x.length ∧ FromEquations x ∧
    ∀ t : ℕ, M.Outputs x.entries (verdict (x ∈ AutomatonReduction)) t →
      ε * (x.length * √(logStar x.length)) ≤ t

theorem image_worst (h : HardWitness) : ImageWorst := by
  intro M
  by_contra! fast
  let enough (n : ℕ) := {t | ∀ x : Input, x.length = n → FromEquations x →
    M.Outputs x.entries (verdict (x ∈ AutomatonReduction)) t}
  have suffice (ε : ℝ) (pos : 0 < ε) : ∀ᶠ n : ℕ in atTop, ⌊ε * (n * √(logStar n))⌋₊ ∈ enough n := by
    obtain ⟨n₀, fast⟩ := fast ε pos
    filter_upwards [eventually_ge_atTop n₀]
    rintro _ large x rfl image
    obtain ⟨t, outputs, lt⟩ := fast x large image
    exact outputs.mono (Nat.le_floor lt.le)
  obtain ⟨n₀, halts⟩ := eventually_atTop.1 (suffice 1 one_pos)
  refine image_hard h ⟨M, fun n => sInf (enough n), n₀,
    .of_bound fun ε pos => (suffice ε pos).mono fun n mem => ?_,
    fun x large => Nat.sInf_mem ⟨_, halts _ large⟩ x rfl⟩
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact (Nat.cast_le.2 (Nat.sInf_le mem)).trans (Nat.floor_le (by positivity))

theorem all_powers (p : Rounded.Powers) : Conclusions ∧ ImageWorst :=
  ⟨powers_results p, image_worst (Rounded.power_hard p)⟩

theorem all_silent (p : Effect.Alternative) : Conclusions ∧ ImageWorst :=
  ⟨silent_results p, image_worst (hard_from_alternative p)⟩

theorem all_original (s : Speedup) : Conclusions ∧ ImageWorst :=
  all_powers (Rounded.of_speedup s)

#print axioms Equations.unique_reduces
#print axioms Equations.strict_mem
#print axioms legitimate
#print axioms reduces_long
#print axioms LongReduction.pullback
#print axioms image_hard
#print axioms image_worst
#print axioms all_powers
#print axioms all_silent
#print axioms all_original
end RamLinearTime
