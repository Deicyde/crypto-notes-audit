namespace DepthHierarchy
open ProofSystems LK
variable {U : Type} {Φ : CNF U} {𝒟 : Formula U → Prop} {r : ℕ}

/-- Each requested premise can use an earlier line with contained support.
The order of that line and the number of repeats play no role. -/
def BySupport (Φ : CNF U) (prior : List (Line U)) (Γ : Line U) : Prop :=
  ∃ ps, Infers Φ ps Γ ∧ ∀ need ∈ ps, ∃ actual ∈ prior, actual ⊆ need

structure SupportRefutation (Allowed : Formula U → Prop) (Φ : CNF U) (lines : List (Line U)) : Prop where
  derivation : Derivation (BySupport Φ) lines
  empty : [] ∈ lines
  allowed : ∀ Γ ∈ lines, ∀ φ ∈ Γ, Allowed φ

theorem LK.Refutation.toSupport {lines} (R : Refutation 𝒟 Φ lines) : SupportRefutation 𝒟 Φ lines :=
  ⟨by
    have dd := R.derivation
    clear R
    induction dd with
    | nil => exact .nil
    | @cons _ ps _ _ step sub ih =>
      exact ih.cons (premises := ps) ⟨ps, step, fun Δ h => ⟨Δ, h, fun _ p => p⟩⟩ sub, R.empty, R.allowed⟩

theorem Defender.Accepts.headOn {A : Defender Φ 𝒟 r} {Δ Γ : Line U} {φ} {K : Set (Formula U)}
    (h : A.Accepts Δ) (sub : Δ ⊆ φ :: Γ) (hΔ : 𝒟 (.or Δ)) (hK : A.Shows K)
    (decided : .or Δ ∈ K ∨ (Formula.or Δ).neg ∈ K) (rest : ∀ ψ ∈ Γ, ψ ∉ K) : φ ∈ K := by
  obtain ⟨ψ, hψ, yes⟩ := h.member hΔ hK decided
  exact (List.mem_cons.1 (sub hψ)).elim (· ▸ yes) fun hψ => (rest ψ hψ yes).elim

theorem Defender.accepts_support (A : Defender Φ 𝒟 r) (hr : 4 ≤ r) (hΦ : Φ.WidthAtMost 3) {prior Γ}
    (source : BySupport Φ prior Γ) (hΓ : 𝒟 (.or Γ)) (main : 𝒟 (principal Γ))
    (lines : ∀ Δ ∈ prior, 𝒟 (.or Δ)) (accepted : ∀ Δ ∈ prior, A.Accepts Δ) : A.Accepts Γ := by
  obtain ⟨ps, step, supplied⟩ := source
  have takeLine (Δ) (m : Δ ∈ ps) : ∃ E, E ⊆ Δ ∧ 𝒟 (.or E) ∧ A.Accepts E := by
    obtain ⟨E, hE, sub⟩ := supplied _ m
    exact ⟨E, sub, lines E hE, accepted E hE⟩
  intro K hK no
  cases step with
  | @clause C hC =>
    exact A.accepts_of_infers hr hΦ (.clause hC) hΓ main (by simp) (by simp) K hK no
  | excludedMiddle y =>
    exact A.accepts_of_infers hr hΦ (.excludedMiddle y) hΓ main (by simp) (by simp) K hK no
  | @weaken Δ _ sub =>
    obtain ⟨E, subE, valid, ok⟩ := takeLine Δ (by simp)
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hΓ hK no [.or E]
    obtain ⟨φ, hφ, yes⟩ := ok.member valid hK (decided _ (by simp))
    exact none φ (sub (subE hφ)) yes
  | cut φ =>
    obtain ⟨E, subE, validE, okE⟩ := takeLine (φ :: Γ) (by simp)
    obtain ⟨F, subF, validF, okF⟩ := takeLine (φ.neg :: Γ) (by simp)
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hΓ hK no [.or E, .or F]
    exact A.one_value hK (okE.headOn subE validE hK (decided _ (by simp)) none)
      (okF.headOn subF validF hK (decided _ (by simp)) none)
  | @or θ Θ Γ hθ =>
    obtain ⟨E, subE, valid, ok⟩ := takeLine (θ :: Γ) (by simp)
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hΓ hK no [.or Θ, .or E]
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 none
    exact A.or_false hK main ((decided (.or Θ) (by simp)).resolve_left first) θ hθ
      (ok.headOn subE valid hK (decided _ (by simp)) rest)
  | and Θ Γ =>
    obtain ⟨K, hK, no, none, decided⟩ := A.ask_about hr hΓ hK no [.and Θ]
    have wrong := (decided (.and Θ) (by simp)).resolve_left (none _ (by simp))
    rw [principal] at main
    rw [Formula.neg_and] at wrong main
    obtain ⟨_, member, blamed⟩ := A.or_true hK main wrong
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 member
    have premise : θ :: Γ ∈ Θ.map (· :: Γ) := List.mem_map.2 ⟨θ, hθ, rfl⟩
    obtain ⟨E, subE, valid, ok⟩ := takeLine _ premise
    obtain ⟨K, hK, kept, decided⟩ := A.move hK [_, θ.neg] [.or E]
      (List.forall_mem_cons.2 ⟨no, List.forall_mem_singleton.2 blamed⟩) (by simp; omega)
    have rest := (List.forall_mem_cons.1 (A.or_false hK hΓ (kept _ (.head _)))).2
    exact A.one_value hK (ok.headOn subE valid hK (decided _ (by simp)) rest) (kept _ (by simp))

theorem Defensible.support_lines {d k S : ℕ} (h : Defensible Φ (d + 1) k (S * 2) r)
    (hr : 4 ≤ r) (hΦ : Φ.WidthAtMost 3) {lines}
    (R : SupportRefutation (DepthFanIn d k) Φ lines) : S ≤ lines.length := by
  by_contra! short
  obtain ⟨A⟩ := h (lines.map .or ++ lines.map principal) (by simp; omega) (by
    refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun Γ hΓ => .or (R.allowed Γ hΓ), List.forall_mem_map.2 fun Γ hΓ => ?_⟩
    unfold principal
    split
    · exact (R.allowed _ hΓ _ (.head _)).mono d.le_succ le_rfl
    · exact (R.allowed _ hΓ _ (.head _)).neg.mono d.le_succ le_rfl
    · exact .or (by simp))
  have line : ∀ Γ ∈ lines, Formula.or Γ ∈ lines.map .or ++ lines.map principal ∨ DepthFanIn 0 k (.or Γ) :=
    fun Γ hΓ => .inl (List.mem_append_left _ (List.mem_map_of_mem hΓ))
  refine A.not_accepts_nil (by omega) (line _ R.empty) (R.derivation.forall_mem_within ?_ _ R.empty)
  exact fun premises Γ step hΓ sub => A.accepts_support hr hΦ step (line Γ hΓ)
    (.inl (List.mem_append_right _ (List.mem_map_of_mem hΓ))) fun Δ hΔ => line Δ (sub hΔ)

theorem exactFanIn {d k n : ℕ} {lines} (hard : Defensible Φ (d + 1) k (2 ^ n * 2) (4 * n))
    (hn : 2 ≤ n) (three : Φ.WidthAtMost 3) (R : SupportRefutation (DepthFanIn d k) Φ lines) :
    2 ^ n ≤ lines.length :=
  hard.support_lines (by omega) three R

theorem exactDepth {d k n : ℕ} {lines} (hard : Defensible Φ (d + 1) k (2 ^ n * 2) (4 * n))
    (hn : 2 ≤ n) (three : Φ.WidthAtMost 3) (R : SupportRefutation (Depth d) Φ lines) :
    2 ^ n ≤ lines.length :=
  exactFanIn hard hn three ⟨R.derivation, R.empty, fun Γ hΓ φ hφ => (R.allowed Γ hΓ φ hφ).depthFanIn⟩

/-- Only the children of a gate still require a fixed choice of enumeration.
Each line itself is a set. Each context ranges over all finitely supported sets. -/
def support (Γ : Line U) : Set (Formula U) := {φ | φ ∈ Γ}

@[simp] theorem support_cons (φ : Formula U) (Γ : Line U) :
    support (φ :: Γ) = insert φ (support Γ) := by
  ext ψ
  simp [support]
  rfl

inductive SetStep (Φ : CNF U) : List (Set (Formula U)) → Set (Formula U) → Prop
  | clause {C} : C ∈ Φ → SetStep Φ [] (support (C.map .lit))
  | excludedMiddle (y : U) : SetStep Φ [] {.lit (y, true), .lit (y, false)}
  | weaken {Γ Δ : Line U} : support Γ ⊆ support Δ → SetStep Φ [support Γ] (support Δ)
  | cut (φ : Formula U) (Γ : Line U) :
      SetStep Φ [insert φ (support Γ), insert φ.neg (support Γ)] (support Γ)
  | or {θ Θ} (Γ : Line U) : θ ∈ Θ →
      SetStep Φ [insert θ (support Γ)] (insert (.or Θ) (support Γ))
  | and (Θ Γ : Line U) :
      SetStep Φ (Θ.map (fun θ => insert θ (support Γ))) (insert (.and Θ) (support Γ))

theorem SetStep.realize {ps X} (r : SetStep Φ ps X) :
    ∃ Γ qs, support Γ = X ∧ Infers Φ qs Γ ∧ qs.map support = ps := by
  cases r with
  | @clause C h => exact ⟨C.map .lit, [], rfl, .clause h, rfl⟩
  | excludedMiddle y =>
    refine ⟨[.lit (y,true), .lit (y,false)], [], ?_, .excludedMiddle y, rfl⟩
    ext ψ
    simp [support]
    rfl
  | @weaken Γ Δ sub => exact ⟨Δ, [Γ], rfl, .weaken (fun _ h => sub h), rfl⟩
  | cut φ Γ => exact ⟨Γ, _, rfl, .cut φ Γ, by simp⟩
  | @or θ Θ Γ h => exact ⟨.or Θ :: Γ, _, support_cons _ _, .or Γ h, by simp⟩
  | and Θ Γ => exact ⟨.and Θ :: Γ, _, support_cons _ _, .and Θ Γ, by simp [Function.comp_def]⟩

/-- The set rules can even use smaller earlier sets in place of the requested premises. -/
def SetUse (Φ : CNF U) (prior : List (Set (Formula U))) (X : Set (Formula U)) : Prop :=
  ∃ ps, SetStep Φ ps X ∧ ∀ need ∈ ps, ∃ actual ∈ prior, actual ⊆ need

theorem SetStep.relax {ps X} (step : SetStep Φ ps X) : SetUse Φ ps X :=
  ⟨ps, step, fun P h => ⟨P, h, fun _ p => p⟩⟩

theorem pack {L} (D : Derivation (SetUse Φ) L) :
    ∃ lines, lines.map support = L ∧ Derivation (BySupport Φ) lines := by
  induction D with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons _ step sub ih =>
    obtain ⟨prior, old, valid⟩ := ih
    obtain ⟨ps, step, used⟩ := step
    obtain ⟨Γ, qs, head, rule, sources⟩ := step.realize
    refine ⟨Γ :: prior, by rw [List.map_cons, head, old],
      valid.cons (premises := prior) ⟨qs, rule, ?_⟩ (fun _ h => h)⟩
    intro need h
    obtain ⟨actual, present, incl⟩ := used (support need) (sources ▸ List.mem_map_of_mem h)
    have mem := sub present
    rw [← old] at mem
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp mem
    exact ⟨E, hE, fun _ p => incl p⟩

theorem pack_refutation {L} (D : Derivation (SetUse Φ) L) (empty : ∅ ∈ L)
    (allowed : ∀ Γ ∈ L, ∀ φ ∈ Γ, 𝒟 φ) :
    ∃ lines, lines.length = L.length ∧ SupportRefutation 𝒟 Φ lines := by
  obtain ⟨lines, rfl, d⟩ := pack D
  refine ⟨lines, by simp, d, ?_, fun Γ h φ hφ => allowed _ (List.mem_map_of_mem h) φ hφ⟩
  obtain ⟨Γ, hΓ, eq⟩ := List.mem_map.mp empty
  cases Γ with
  | nil => exact hΓ
  | cons θ Γ =>
    have bad : θ ∈ support (θ :: Γ) := List.Mem.head _
    rw [eq] at bad
    exact bad.elim

theorem set_lines {d k n : ℕ} {L} (hard : Defensible Φ (d + 1) k (2 ^ n * 2) (4 * n))
    (hn : 2 ≤ n) (three : Φ.WidthAtMost 3) (D : Derivation (SetUse Φ) L) (empty : ∅ ∈ L)
    (allowed : ∀ Γ ∈ L, ∀ φ ∈ Γ, DepthFanIn d k φ) :
    2 ^ n ≤ L.length := by
  obtain ⟨_, length, R⟩ := pack_refutation D empty allowed
  exact length ▸ exactFanIn hard hn three R

theorem set_symbols {d k n : ℕ} {L} (hard : Defensible Φ (d + 1) k (2 ^ n * 2) (4 * n))
    (hn : 2 ≤ n) (three : Φ.WidthAtMost 3) (D : Derivation (SetUse Φ) L) (empty : ∅ ∈ L)
    (allowed : ∀ Γ ∈ L, ∀ φ ∈ Γ, DepthFanIn d k φ)
    (weight : Set (Formula U) → ℕ) (one : ∀ Γ ∈ L, 1 ≤ weight Γ) :
    2 ^ n ≤ (L.map weight).sum := by
  refine (set_lines hard hn three D empty allowed).trans ?_
  clear allowed empty D
  induction L with
  | nil => simp
  | cons Γ L ih =>
    have := ih fun X h => one X (.tail _ h)
    have := one Γ (.head _)
    rw [List.length_cons, List.map_cons, List.sum_cons]
    omega

namespace Padded
def triple (b : Bool) : Clause Unit := [((), b), ((), b), ((), b)]
def instanceCNF : CNF Unit := [triple true, triple false]
def T (b : Bool) : Line Unit := (triple b).map .lit
def prior : List (Line Unit) := [T true, T false]

/-- The two input lines suffice for the cut when they are read as sets. -/
theorem set_cut : SetStep instanceCNF (prior.map support) ∅ := by
  have same (b : Bool) : support (T b) = insert (.lit ((), b)) (support []) := by
    rw [← support_cons]
    ext ψ
    simp [support, T, triple]
  have nil : (∅ : Set (Formula Unit)) = support [] := by
    ext ψ
    simp [support]
  rw [nil]
  change SetStep instanceCNF [support (T true), support (T false)] (support [])
  rw [same, same]
  simpa using SetStep.cut (Φ := instanceCNF) (.lit ((), true)) []

/-- No original rule infers the empty line from any sublist of those two inputs,
even allowing arbitrary reuse of them. -/
theorem no_list_last : ¬ ∃ ps, Infers instanceCNF ps [] ∧ ps ⊆ prior := by
  rintro ⟨ps, step, sub⟩
  generalize eq : ([] : Line Unit) = Λ at step
  cases step with
  | @clause C h =>
    simp [instanceCNF] at h
    rcases h with rfl | rfl <;> contradiction
  | excludedMiddle | or | and => contradiction
  | @weaken Γ Δ incl =>
    subst eq
    have mem := sub (List.Mem.head _)
    simp [prior] at mem
    rcases mem with rfl | rfl <;> exact List.not_mem_nil (incl (List.Mem.head _))
  | cut φ Γ =>
    subst eq
    have mem := sub (List.Mem.head _)
    simp [prior, T, triple] at mem
end Padded

#print axioms Padded.set_cut
#print axioms Padded.no_list_last
#print axioms SetStep.realize
#print axioms SetStep.relax
#print axioms pack
#print axioms pack_refutation
#print axioms set_lines
#print axioms set_symbols
#print axioms Defensible.lk_lines
#print axioms LK.Refutation.toSupport
#print axioms Defender.Accepts.headOn
#print axioms Defender.accepts_support
#print axioms Defensible.support_lines
#print axioms exactFanIn
#print axioms exactDepth
end DepthHierarchy
