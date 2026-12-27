namespace Rules171
open ProofSystems ProofSystems.Frege RandomFrege Filter Topology Real

abbrev Copy := Formula ℕ → Clause ℕ → Prop

/-- Keep each signed literal with its supplied multiplicity. -/
def strict : Copy := fun A C =>
  (C = [] ∧ A = .const false) ∨ A.disjuncts.Perm (C.map Formula.literal)

def valid (copy : Copy) : Prop := ∀ A C, copy A C → A.IsClause C

theorem strict_valid : valid strict := by
  rintro A C (empty | perm)
  · exact Or.inl empty
  · exact Or.inr fun _ => perm.mem_iff

/-- The same conclusion must be obtainable by one instance of a fixed rule.
Premises may be repeated, reordered or added in G. -/
def based (F G : System) : Prop :=
  ∀ r ∈ G, ∀ σ : ℕ → Formula ℕ, ∃ s ∈ F, ∃ τ : ℕ → Formula ℕ,
    s.conclusion.subst τ = r.conclusion.subst σ ∧
    s.premises.map (Formula.subst τ) ⊆ r.premises.map (Formula.subst σ)

theorem self (F : System) : based F F :=
  fun r mem σ => ⟨r, mem, σ, rfl, fun _ h => h⟩

def proves (G : System) (copy : Copy) (d : ℕ) (Φ : CNF ℕ) (lines : List (Formula ℕ)) : Prop :=
  (Derivation (G.Infers fun A => ∃ C ∈ Φ, copy A C) lines ∧ .const false ∈ lines) ∧
    ∀ A ∈ lines, A.alternations ≤ d

theorem same_lines {F G : System} {copy : Copy} {d : ℕ} {Φ : CNF ℕ}
    {lines : List (Formula ℕ)} (base : based F G) (ok : valid copy)
    (h : proves G copy d Φ lines) : RefutesInDepth F d Φ lines := by
  rcases h with ⟨⟨der, zero⟩, depth⟩
  refine ⟨⟨?_, zero⟩, depth⟩
  clear zero depth
  induction der with
  | nil => exact .nil
  | cons _ step sub ih =>
    cases step with
    | hypothesis hyp =>
      obtain ⟨C, mem, p⟩ := hyp
      exact .cons ih (.hypothesis ⟨C, mem, ok _ _ p⟩) sub
    | @rule r σ mem =>
      obtain ⟨s, hs, τ, eq, incl⟩ := base r mem σ
      rw [← eq]
      exact .cons ih (.rule τ hs) (fun _ h => sub (incl h))

/-- The universal quantifiers are inside the event, after the sample. -/
def robust (F : System) (a d n : ℕ) (Φ : CNF (Fin n)) : Prop :=
  ¬ Φ.Satisfiable ∧ ∀ G copy, based F G → valid copy → ∀ lines,
    proves G copy d (overNat Φ) lines → n ^ a < proofSize lines

theorem event_iff (F : System) (a d n : ℕ) (Φ : CNF (Fin n)) :
    robust F a d n Φ ↔ (¬ Φ.Satisfiable ∧ ∀ lines,
      RefutesInDepth F d (overNat Φ) lines → n ^ a < proofSize lines) := by
  constructor
  · exact fun h => ⟨h.1, h.2 F (fun A C => A.IsClause C) (self F) (fun _ _ h => h)⟩
  · exact fun h => ⟨h.1, fun _ _ b v lines proof => h.2 lines (same_lines b v proof)⟩

theorem random (h : RandomCNFsAreHard) (F : System) (a c d : ℕ) (k m : ℕ → ℕ)
    (hk : (fun n => (k n : ℝ)) =Θ[atTop] (fun n => logb 2 n))
    (hm : ∀ᶠ n in atTop, 2 ^ k n * n ≤ m n ∧ (m n : ℝ) ≤ 2 ^ k n * n * logb 2 n ^ c) :
    Tendsto (fun n => RandomCNF.prob n (k n) (m n) (robust F a d n)) atTop (𝓝 1) := by
  have eq (n : ℕ) : robust F a d n = (fun Φ => ¬ Φ.Satisfiable ∧ ∀ lines,
      RefutesInDepth F d (overNat Φ) lines → n ^ a < proofSize lines) :=
    funext fun Φ => propext (event_iff F a d n Φ)
  simp_rw [eq]
  exact h F a c d k m hk hm

theorem sparse (h : SparseCNFsAreHard) (F : System) (ε : ℝ) (a c d q : ℕ)
    (pos : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ε * logb 2 n ≤ k →
    ∀ Φ : CNF ℕ, Φ.vars.card ≤ n → Width Φ k → Overlap Φ q → Degree Φ (2 ^ k * logb 2 n ^ c) →
    ∀ G copy, based F G → valid copy → ∀ lines, proves G copy d Φ lines →
    n ^ a < distinctSubformulas lines ∧ n ^ a < proofSize lines :=
  (h F ε a c d q pos).mono fun _ hn k wide Φ vars width overlap degree _ _ b v lines proof =>
    hn k wide Φ vars width overlap degree lines (same_lines b v proof)

#print axioms strict_valid
#print axioms self
#print axioms same_lines
#print axioms event_iff
#print axioms random
#print axioms sparse
end Rules171
namespace Rules171
open ProofSystems ProofSystems.Frege RandomFrege

theorem nodup {α : Type} [DecidableEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, nodup (l.filter fun b => !b == a)⟩
termination_by l => l.length
decreasing_by
  have := List.length_filter_le (fun b => !b == a) l
  simp only [List.length_cons]
  omega

theorem sub_mono {short long : List (Formula ℕ)} (h : short ⊆ long) :
    distinctSubformulas short ≤ distinctSubformulas long := by
  unfold distinctSubformulas
  rw [← List.toFinset_card_of_nodup (nodup _)]
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro A hA
  simp only [List.mem_toFinset, List.mem_eraseDups, List.mem_flatMap] at hA ⊢
  obtain ⟨B, mem, sub⟩ := hA
  exact ⟨B, h mem, sub⟩

/-- Derivation stores newest lines first. Removing everything newer than the
    last occurrence of false gives a terminal refutation under the same copy rule. -/
theorem terminal {G : System} {copy : Copy} {d : ℕ} {Φ : CNF ℕ} {lines : List (Formula ℕ)}
    (h : proves G copy d Φ lines) :
    ∃ tail, let out := Formula.const false :: tail
            proves G copy d Φ out ∧ proofSize out ≤ proofSize lines ∧
              distinctSubformulas out ≤ distinctSubformulas lines := by
  rcases h with ⟨⟨der, found⟩, depth⟩
  induction der with
  | nil => simp at found
  | @cons earlier _ line valid step sub ih =>
    rcases List.mem_cons.mp found with eq | tail
    · subst line
      exact ⟨earlier, ⟨⟨.cons valid step sub, List.mem_cons_self⟩, depth⟩, le_rfl, le_rfl⟩
    · obtain ⟨out, proof, size, count⟩ := ih (fun A mem => depth A (List.mem_cons_of_mem _ mem)) tail
      refine ⟨out, proof, size.trans ?_, count.trans (sub_mono (List.subset_cons_of_subset _ (List.Subset.refl _)))⟩
      simp [proofSize]

#print axioms nodup
#print axioms sub_mono
#print axioms terminal
end Rules171
