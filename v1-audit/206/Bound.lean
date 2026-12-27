import RealLDC.Statements

/- A decoder need not terminate on bad coins, on inputs outside the promise,
   or even on consistent replies unless that run is counted toward success. -/
namespace LengthAudit
open Cryptography (QueryAlg)
open RealLDC MeasureTheory Real

variable {K : Type} [RCLike K] {n k : ℕ}

abbrev Tree (K : Type) (n : ℕ) := QueryAlg (Fin n) K K
abbrev Cache (K : Type) (n : ℕ) := Fin n → Option K
abbrev Policy (K : Type) (n : ℕ) := List K → Option (K ⊕ Fin n)
abbrev Event (K : Type) (n : ℕ) := K ⊕ (Fin n × List K)

variable (P : Policy K n) (w : Fin n → K)

/-- Most recent answer first. None means the machine never produces another
    action. A repeated probe does not consume the distinct-position budget. -/
inductive Hit : Cache K n → List K → ℕ → K → Prop
  | done {M l q y} (h : P l = some (.inl y)) : Hit M l q y
  | repeatRead {M l q y i} (h : P l = some (.inr i)) (known : M i = some (w i))
      (rest : Hit M (w i :: l) q y) : Hit M l q y
  | fresh {M l q y i} (h : P l = some (.inr i)) (new : M i = none)
      (rest : Hit (Function.update M i (some (w i))) (w i :: l) q y) : Hit M l (q+1) y

/-- Run through all repeated probes until the next return or first fresh probe.
    This relation may have no result. It does not depend on the unread word. -/
inductive Ready (M : Cache K n) : List K → Event K n → Prop
  | done {l y} (h : P l = some (.inl y)) : Ready M l (.inl y)
  | fresh {l i} (h : P l = some (.inr i)) (new : M i = none) : Ready M l (.inr (i,l))
  | again {l i a z} (h : P l = some (.inr i)) (known : M i = some z)
      (rest : Ready M (z :: l) a) : Ready M l a

variable {P w} {M : Cache K n} {l : List K} {q : ℕ} {y : K} {a b : Event K n}

theorem unique (h : Ready P M l a) (g : Ready P M l b) : a = b := by
  induction h generalizing b with
  | done e => cases g <;> grind
  | fresh e miss => cases g <;> grind
  | again e known rest ih =>
    cases g with
    | again f known' rest' =>
      have eq := Option.some.inj (e.symm.trans f)
      cases Sum.inr.inj eq
      cases Option.some.inj (known.symm.trans known')
      exact ih rest'
    | _ => grind

theorem first (h : Hit P w M l q y) : ∃ a, Ready P M l a := by
  induction h with
  | done e => exact ⟨_, .done e⟩
  | repeatRead e known _ ih =>
    obtain ⟨a,g⟩ := ih
    exact ⟨a, .again e known g⟩
  | fresh e new => exact ⟨_, .fresh e new⟩

noncomputable def action (P : Policy K n) (M : Cache K n) (l : List K) : Event K n := by
  classical
  exact if h : ∃ a, Ready P M l a then Classical.choose h else .inl 0

theorem identified (h : Ready P M l a) : action P M l = a := by
  have ex := Exists.intro (p := Ready P M l) a h
  unfold action
  rw [dif_pos ex]
  exact unique (Classical.choose_spec ex) h

noncomputable def build (P : Policy K n) (q : ℕ) (M : Cache K n) (a : Event K n) : Tree K n :=
  match q, a with
  | _, .inl y => .ret y
  | 0, .inr _ => .ret 0
  | m+1, .inr (i,l) => .ask i fun z =>
      let M' := Function.update M i (some z)
      build P m M' (action P M' (z :: l))

theorem capped (P : Policy K n) (q : ℕ) (M : Cache K n) (a : Event K n) :
    (build P q M a).AtMost q := by
  induction q generalizing M a with
  | zero => cases a <;> simp [build, QueryAlg.AtMost]
  | succ q ih =>
    cases a with
    | inl => simp [build, QueryAlg.AtMost]
    | inr p => rcases p with ⟨i,l⟩; simp only [build, QueryAlg.AtMost]; exact fun _ => ih _ _

theorem unchanged (h : Hit P w M l q y) :
    (build P q M (action P M l)).run w = y := by
  induction h with
  | done e => rw [identified (.done e)]; simp [build, QueryAlg.run]
  | repeatRead e known rest ih =>
    obtain ⟨a,g⟩ := first rest
    rw [identified (.again e known g), ← identified g]
    exact ih
  | fresh e new rest ih =>
    rw [identified (.fresh e new)]
    simpa only [build, QueryAlg.run] using ih

/-- Common random tape, arbitrary adaptive queries and a measurable
    event of success within budget. No condition on other runs. -/
def Recovers (q : ℕ) (ρ : ℝ) (C : (Fin k → K) →ₗ[K] Fin n → K) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ (Ω : Type) (events : MeasurableSpace Ω) (μ : Measure Ω),
    IsProbabilityMeasure μ ∧ ∃ T : Fin k → Ω → Policy K n,
    ∀ (x : Fin k → K) (j : Fin k) (w : Fin n → K),
      (hammingDist w (C x) : ℝ) ≤ ρ * (n : ℝ) →
      ∃ S : Set Ω, MeasurableSet S ∧ ε ≤ μ.real S ∧
        ∀ ω ∈ S, Hit (T j ω) w (fun _ => none) [] q (x j)

theorem covers {q : ℕ} {ρ : ℝ} {C : (Fin k → K) →ₗ[K] Fin n → K}
    (h : Recovers q ρ C) : IsLocallyDecodable q ρ C := by
  obtain ⟨ε, hε, Ω, events, μ, prob, T, success⟩ := h
  letI : MeasurableSpace Ω := events
  letI : IsProbabilityMeasure μ := prob
  let A : Fin k → Decoder K n q := fun j =>
    { Ω := Ω, coins := μ, tree := fun ω =>
        build (T j ω) q (fun _ => none) (action (T j ω) (fun _ => none) []),
      atMost := fun ω => capped _ _ _ _ }
  refine ⟨ε, hε, A, fun x j w close => ?_⟩
  obtain ⟨S, measurable, mass, hit⟩ := success x j w close
  refine ⟨S, measurable, mass, fun ω member => ?_⟩
  exact unchanged (hit ω member)

theorem explicitBound (h : LengthBound) :
    ∀ q : ℕ, 2 ≤ q → ∃ c : ℝ, 0 < c ∧
    ∀ (F : Type) [RCLike F] (d N : ℕ) (ρ : ℝ) (C : (Fin d → F) →ₗ[F] Fin N → F),
      0 < ρ → ρ ≤ 1 → Recovers q ρ C → 4 * (q : ℝ) ≤ ρ * (d : ℝ) →
      let L := logb 2 (ρ * (d : ℝ) / (q : ℝ))
      c * L ^ ((q : ℝ) / ((q : ℝ) - 1)) / logb 2 L ≤ logb 2 (N : ℝ) := by
  intro q hq
  obtain ⟨c, pos, bound⟩ := h q hq
  exact ⟨c, pos, fun F _ d N ρ C _ _ hC big => bound F d N ρ C (covers hC) big⟩

theorem three : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) = (3 : ℝ) / 2 := by norm_num

#print axioms unique
#print axioms unchanged
#print axioms covers
#print axioms explicitBound
#print axioms three
end LengthAudit
