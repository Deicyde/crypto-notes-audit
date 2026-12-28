/-- A witness must be a nonempty subset with equal weights, as in the paper. -/
def Spread (X : Set (V → A)) (I : Finset V) (x : V → A) : Prop :=
  ∃ (S : Finset (V → A)) (h : S.Nonempty), (∀ x' ∈ S, x' ∈ X ∧ EqOn x' x I) ∧
    ∀ (J : Finset V) γ, Disjoint J I → (unifOn S h).pr (EqOn · γ J) ≤ (2 / Fintype.card A) ^ #J

/-- Check the finite fraction on the actual set of rows, allowing an empty prescription. -/
theorem fraction_of_rows (S : Finset (V → A)) (h : S.Nonempty) (J : Finset V) (γ : V → A) :
    (unifOn S h).pr (EqOn · γ J) =
      (Nat.card {z // z ∈ S ∧ EqOn z γ J} : ℝ) / S.card := by
  classical
  rw [pr_unifOn]
  have e : {z // z ∈ S ∧ EqOn z γ J} ≃ ↥(S.filter (fun z => EqOn z γ J)) :=
    Equiv.subtypeEquivRight fun z => (Finset.mem_filter (p := fun z => EqOn z γ J)).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem uniform_part {Ω : Type} [Fintype Ω] [Nonempty Ω] {P : Ω → Prop}
    (pos : 0 < (unif Ω).pr P) :
    ∃ (S : Finset Ω) (h : S.Nonempty), (unif Ω).cond P = unifOn S h := by
  classical
  obtain ⟨x, _, hx⟩ := Law.pr_pos_iff.mp pos
  have ne : (Finset.univ.filter P).Nonempty := ⟨x, by simp [hx]⟩
  exact ⟨_, ne, unif_cond P ne⟩
