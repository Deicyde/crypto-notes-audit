
/-- One library machine follows *all* halting computations with the empty
    guess stream. No condition is imposed on the nonhalting inputs. -/
theorem follows (M : Machine) :
    ∃ (V : Complexity.WordRAM.Machine) (K : ℕ), ∀ (x : Input) (t : ℕ),
      M.after x [] t ∈ [.accept,.reject] →
      V.Outputs x.entries (verdict (M.after x [] t = .accept)) (K * (t + x.length.log2 + 1)) := by
  let A := {p : Input × ℕ // M.after p.1 [] p.2 ∈ [.accept,.reject]}
  let src (a : A) := a.val.1
  let budget (a : A) := a.val.2
  let entries (a : A) := (src a).entries
  let halting (a : A) := {t | M.after (src a) [] t ∈ [Instr.accept, .reject]}
  have halts (a : A) : budget a ∈ halting a := a.property
  have last (a : A) : sInf (halting a) ∈ halting a := Nat.sInf_mem ⟨_,halts a⟩
  have answer (a : A) : M.after (src a) [] (budget a) = .accept ↔
      M.after (src a) [] (sInf (halting a)) = .accept := by
    have same : M.after (src a) [] (budget a) = M.after (src a) [] (sInf (halting a)) :=
      congrArg M.program.fetch (run_of_halted (last a) (Nat.sInf_le (halts a)))
    rw [same]
  have hx := listed_input entries budget
  have words := computed_words (x := src) hx.length M.factor
  obtain ⟨state, -⟩ := computed_steady (input := entries) (T := budget) (τ := fun a => sInf (halting a))
    (A := fun a => (machine M.program (2 ^ ((M.factor + 1) * ((src a).length.log2 + 1))) (entries a) fun _ => 0).automaton
      (2 ^ ((M.factor + 1) * ((src a).length.log2 + 1)) + 2))
    (fun _ s => M.program.getD (s % (M.program.length + 1)) .reject ∈ [Instr.accept, .reject])
    (machine_steps words hx fun _ _ => ConstTime.const _ 0) (fun _ _ => ⟨rfl, rfl, rfl⟩) ((words.add (ConstTime.const _ 2)).pow _)
    (fun _ => RegisterMachine.automaton_below (Nat.le_add_left ..)) (test_line within_index (· ∈ [Instr.accept, .reject]))
    (fun a i le => by
      rw [line_nil (x := src a)]
      exact ⟨fun halted => le.antisymm (Nat.sInf_le (s := halting a) halted), fun eq => eq ▸ last a⟩)
    (Affords.allowance (.of_le fun a => Nat.sInf_le (halts a)))
  have decided : Decided entries budget fun a => M.after (src a) [] (budget a) = .accept :=
    (test_line (p := M.program) state (· = .accept)).congr fun q => by
      rw [line_nil (x := src q.1)]
      exact answer q.1
  obtain ⟨V,K,outputs⟩ := decided.exists_machine
  refine ⟨V,K,fun x t hx' => ?_⟩
  have out : V.Outputs x.entries (verdict (M.after x [] t = .accept))
      (K * (t + (Complexity.WordRAM.scale x.entries).log2 + 1)) := outputs ⟨(x,t),hx'⟩
  rwa [x.scale_eq] at out

open Classical Filter

def Correct (M : Machine) (x : Input) (t : ℕ) : Prop :=
  M.after x [] t = if x ∈ AutomatonReduction then .accept else .reject

theorem simulates_correct (M : Machine) :
    ∃ (V : Complexity.WordRAM.Machine) (K : ℕ), ∀ (x : Input) (t : ℕ),
      Correct M x t → V.Outputs x.entries (verdict (x ∈ AutomatonReduction)) (K * (t + 2 * x.length)) := by
  obtain ⟨V,K,ok⟩ := follows M
  refine ⟨V,K,fun x t h => ?_⟩
  unfold Correct at h
  have halt : M.after x [] t ∈ [.accept,.reject] := by rw [h]; split <;> simp
  have eq : M.after x [] t = .accept ↔ x ∈ AutomatonReduction := by rw [h]; split <;> simp_all
  have out := ok x t halt
  rw [eq] at out
  exact out.mono (Nat.mul_le_mul_left K (by have := log2_add_one_le x; omega))

def FastOnImage : Prop :=
  ∃ (M : Machine) (F : ℕ → ℕ) (n₀ : ℕ), Small F ∧
    ∀ x : Input, n₀ ≤ x.length → FromEquations x → Correct M x (F x.length)

theorem no_fast_on_image (h : HardWitness) : ¬ FastOnImage := by
  rintro ⟨M,F,n₀,small,works⟩
  obtain ⟨V,K,ok⟩ := simulates_correct M
  exact image_hard h ⟨V,fun n => K * (F n + 2*n),n₀,
    (Small.add small (small_id.const_mul 2)).const_mul K,fun x le hx => ok x _ (works x le hx)⟩

theorem stay {M : Machine} {x : Input} {s t : ℕ} (h : Correct M x s) (le : s ≤ t) : Correct M x t := by
  unfold Correct at *
  have halt : M.after x [] s ∈ [.accept,.reject] := by rw [h]; split <;> simp
  exact (congrArg M.program.fetch (run_of_halted halt le)).trans h

def MemoryWorst : Prop :=
  ∀ M : Machine, ∃ ε : ℝ, 0 < ε ∧ ∀ n₀ : ℕ, ∃ x : Input, n₀ ≤ x.length ∧ FromEquations x ∧
    ∀ t : ℕ, Correct M x t → ε * (x.length * √(logStar x.length)) ≤ t

theorem memory_worst (h : HardWitness) : MemoryWorst := by
  intro M
  by_contra! fast
  let enough (n : ℕ) := {t | ∀ x : Input, x.length = n → FromEquations x → Correct M x t}
  have suffice (ε : ℝ) (pos : 0 < ε) : ∀ᶠ n : ℕ in atTop, ⌊ε * (n * √(logStar n))⌋₊ ∈ enough n := by
    obtain ⟨n₀, fast⟩ := fast ε pos
    filter_upwards [eventually_ge_atTop n₀]
    rintro _ large x rfl image
    obtain ⟨t, outputs, lt⟩ := fast x large image
    exact stay outputs (Nat.le_floor lt.le)
  obtain ⟨n₀, halts⟩ := eventually_atTop.1 (suffice 1 one_pos)
  refine no_fast_on_image h ⟨M, fun n => sInf (enough n), n₀,
    .of_bound fun ε pos => (suffice ε pos).mono fun n mem => ?_,
    fun x large => Nat.sInf_mem ⟨_, halts _ large⟩ x rfl⟩
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact (Nat.cast_le.2 (Nat.sInf_le mem)).trans (Nat.floor_le (by positivity))

theorem both_clocks (p : Rounded.Powers) : Conclusions ∧ ImageWorst ∧ MemoryWorst :=
  ⟨(all_powers p).1,(all_powers p).2,memory_worst (Rounded.power_hard p)⟩

theorem both_silent (p : Effect.Alternative) : Conclusions ∧ ImageWorst ∧ MemoryWorst :=
  ⟨(all_silent p).1,(all_silent p).2,memory_worst (hard_from_alternative p)⟩

#print axioms follows
#print axioms simulates_correct
#print axioms no_fast_on_image
#print axioms stay
#print axioms memory_worst
#print axioms both_clocks
#print axioms both_silent
end RamLinearTime.InMemory
