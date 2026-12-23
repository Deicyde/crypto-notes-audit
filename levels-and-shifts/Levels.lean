import TractableCSP.Induction

/-!
A smaller height for Note 141. The index of a table remembers only which algebras
count it. Among idempotent tables this identifies exactly the isomorphic copies.
The second part of the verification replays the induction using this height.
-/
noncomputable section
namespace TractableCSP.Audit
open Function
variable {ℓ d : ℕ} {V V' : Type} {A : V → Type} [∀ v, Alg ℓ (A v)]

def good (E : OperationTable ℓ d) : Prop :=
  1 < (E.1.val + 1) ∧ (∀ a, E.2 (fun _ => a) = a) ∧ IsTaylor E.2

def profile (E : OperationTable ℓ d) (B : Type) (b : Alg ℓ B) : Prop :=
  E ∈ @tablesUpTo ℓ d B b

def indices (d : ℕ) (A : V → Type) [∀ v, Alg ℓ (A v)] :=
  profile '' {E : OperationTable ℓ d | good E ∧ ∃ v, E ∈ tablesUpTo d (A v)}

def height (d : ℕ) (A : V → Type) [∀ v, Alg ℓ (A v)] : ℕ := (indices d A).ncard

def listLength (d ℓ : ℕ) : ℕ :=
  (profile '' {E : OperationTable ℓ d | good E}).ncard + 1

theorem height_lt_listLength : height d A < listLength d ℓ := by
  unfold height indices listLength
  exact Nat.lt_succ_of_le (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1)
    ((Set.toFinite _).image profile))

variable [∀ v, Finite (A v)]

theorem height_le {B : V → Type} [∀ v, Alg ℓ (B v)] [∀ v, Finite (B v)] (h : ∀ v, NoLater (B v) (A v)) :
    height d B ≤ height d A := by
  unfold height indices
  refine Set.ncard_le_ncard (Set.image_mono ?_) ((Set.toFinite _).image profile)
  rintro E ⟨he, v, mem⟩
  exact ⟨he, v, (h v).tablesUpTo mem⟩

theorem height_lt {top : V} [Nontrivial (A top)] (taylor : TaylorAlg (A top))
    (largest : ∀ v, Nat.card (A v) ≤ Nat.card (A top)) (small : Nat.card (A top) ≤ d)
    (σ : V' → V) (C : ∀ u, Subalg (A (σ u)))
    (proper : ∀ u, HasQuotient (A (σ u)) (A top) → C u ≠ ⊤) : height d (fun u => C u) < height d A := by
  have two : 1 < Nat.card (A top) := Finite.one_lt_card_iff_nontrivial.2 inferInstance
  obtain ⟨n, size⟩ := Nat.exists_eq_add_one.2 (Nat.card_pos (α := A top))
  let e : A top ≃ Fin (n + 1) := Finite.equivFinOfCardEq size
  let E : OperationTable ℓ d := ⟨⟨n, by omega⟩, fun x => e (w fun i => e.symm (x i))⟩
  have counted : E ∈ tablesUpTo d (A top) := .inr ⟨e, e.surjective, by simp [E]⟩
  have eligible : good E := ⟨size ▸ two, by simp [E], taylor.comp e.symm e⟩
  unfold height indices
  refine Set.ncard_lt_ncard ⟨Set.image_mono ?_, fun sub => ?_⟩ ((Set.toFinite _).image profile)
  · rintro F ⟨hf, u, mem⟩
    exact ⟨hf, σ u, (C u).noLater.tablesUpTo mem⟩
  obtain ⟨F, ⟨_, u, mem⟩, eq⟩ := sub ⟨E, ⟨eligible, top, counted⟩, rfl⟩
  have mem' : E ∈ tablesUpTo d (C u) := by
    change profile E (C u) _
    rw [← eq]
    exact mem
  obtain (smaller : n + 1 < Nat.card (C u)) | ⟨π, onto, hom⟩ := mem'
  · have := (C u).noLater.card_le.trans (largest _)
    omega
  · have copy : HasQuotient (C u) (A top) := ⟨e.symm ∘ π, fun x => by simp [hom x, E], e.symm.surjective.comp onto⟩
    have not_smaller := not_lt.2 ((largest (σ u)).trans copy.card_le)
    exact not_smaller (Subalg.card_lt (proper u (((C u).noLater.resolve_left not_smaller).trans copy)))

end TractableCSP.Audit
end
