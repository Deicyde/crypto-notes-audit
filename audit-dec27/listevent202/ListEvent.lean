import RandomLinearCodes.Statements
import RandomLinearCodes.LowerBounds.Codes

/-! Formalize the extra side conditions that might appear to be missing
from note 202 and compare the quantifiers in Theorem 1.1 to two simultaneous
requirements on the same outcome of the random choice. -/

noncomputable section
namespace RandomLinearCodes.Audit
open Filter Real

theorem dimension {n k : ℕ} {R ε : ℝ} (pos : 0 < k) (eq : (k : ℝ) = R * n)
    (slack : 0 < ε) (gap : ε < 1 - R) : 0 < n ∧ k < n := by
  have hn : 0 < n := by
    by_contra! hz
    have : n = 0 := by omega
    simp [this] at eq
    omega
  have small : R < 1 := by linarith
  have below : (k : ℝ) < (n : ℝ) := by
    rw [eq]
    exact mul_lt_of_lt_one_left (by positivity) small
  exact ⟨hn,by exact_mod_cast below⟩

theorem simultaneous (n : ℕ) (ε : ℝ) (P : ℕ → Prop) :
    (∀ L : ℕ, 1 ≤ L → ((L : ℝ) ≤ ε * n / 60 ∨ (120 / ε) ^ 2 ≤ (n : ℝ)) → P L) ↔
    (∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ ε * n / 60 → P L) ∧
    ((120 / ε) ^ 2 ≤ (n : ℝ) → ∀ L : ℕ, 1 ≤ L → P L) := by
  constructor
  · exact fun h => ⟨fun L hl small => h L hl (.inl small),
      fun large L hl => h L hl (.inr large)⟩
  · exact fun h L hl cases => cases.elim (h.1 L hl) (fun large => h.2 large L hl)

def PaperEvent : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) (R ε : ℝ),
    0 < k → k < n → k = R * n → 0 < ε → ε < 1 - R → 10 ^ (1 / ε) ≤ (Fintype.card F : ℝ) →
    1 - 2 ^ (-n / 15 : ℝ) ≤ (randomLinearCode F n k).pr fun C =>
      let P := fun L : ℕ => AvgRadiusDecodable (C : Set (Fin n → F)) (L / (L + 1) * (1 - R - ε)) L
      (∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ ε * n / 60 → P L) ∧
        ((120 / ε) ^ 2 ≤ (n : ℝ) → ∀ L : ℕ, 1 ≤ L → P L)

theorem event_iff : OneAlphabetForAllLists ↔ PaperEvent := by
  have same (n : ℕ) (ε : ℝ) (P : ℕ → Prop) := propext (simultaneous n ε P)
  constructor
  · intro h F _ _ _ n k R ε hk _ eq pos gap q
    simpa only [same] using h F n k R ε hk eq pos gap q
  · intro h F _ _ _ n k R ε hk eq pos gap q
    simpa only [same] using h F n k R ε hk (dimension hk eq pos gap).2 eq pos gap q

theorem alphabet {q : ℕ} {R ρ : ℝ} {L : ℕ → ℕ} (pos : 0 < R)
    (often : ∃ᶠ n in atTop, CodeExists n q R (1 - ρ) (L n)) : 2 ≤ q := by
  obtain ⟨_,h⟩ := often.exists
  exact (h.nontrivial pos).2

def VolumeWithAlphabet : Prop :=
  ∀ (q : ℕ) (R ε ρ : ℝ) (L : ℕ → ℕ), 2 ≤ q → 0 < R → 0 < ε → ρ = R + ε → ρ < 1 →
    (fun n => logb 2 (L n)) =o[atTop] (fun n => (n : ℝ)) → (∃ᶠ n in atTop, CodeExists n q R (1 - ρ) (L n)) →
    1 / ρ < q ∧ max (ρ * logb 2 (1 / ρ)) (binaryEntropy ρ - 2 / q) ≤ ε * logb 2 q

theorem volume_iff : VolumeBound ↔ VolumeWithAlphabet := by
  constructor
  · exact fun h q R ε ρ L _ => h q R ε ρ L
  · intro h q R ε ρ L pos slack eq gap growthBound often
    exact h q R ε ρ L (alphabet pos often) pos slack eq gap growthBound often

#print axioms dimension
#print axioms simultaneous
#print axioms event_iff
#print axioms alphabet
#print axioms volume_iff

end RandomLinearCodes.Audit
