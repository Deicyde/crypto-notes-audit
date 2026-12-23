import PrintStrict

/-!
# A restricted form of the reduction in Lemma 9.2

Adapted from the pinned note 160 files LowerBound/{Instance,Referee,Reduction}.lean.
Keep the original time estimate while retaining the new syntactic guarantees.
-/

noncomputable section
namespace SizeDepth.Strict
open Complexity ProofSystems Reduction Function Shared
variable {e : List Bool → Tree} {N T : List Bool → ℕ}

/-- A game on a table with local rules is printed as an instance of QBF. -/
theorem from_table {A B C D : Type} [Finite (A × B × C × D)] [Nonempty (A × B × C × D)]
    {P : List Bool → (ℕ → A × B × C × D) → Prop} (hP : IsLocal e N P)
    (he : InTime (fun x => x) (fun x => (e x).word) T) (hN : BTime e N) :
    ∃ Φ : List Bool → QuantifiedFormula, Printable e N T (fun x => encode (Φ x)) ∧ (∀ x, (Φ x).IsClosed ∧ Ready (Φ x)) ∧
      ∀ x, ∃ a₀, (encode (Φ x) ∈ QBF ↔
      Quantified (fun a => ∃ b : ℕ → B, ∀ c : ℕ → C, ∃ d : ℕ → D, P x fun j => (a j, b j, c j, d j)) (inTurns (N x)) a₀) := by
  classical
  obtain ⟨I, _, _, letter, onto⟩ : ∃ (I : Type) (_ : Finite I) (_ : Coded I) (letter : (I → Bool) → A × B × C × D),
      Surjective letter :=
    ⟨A × B × C × D, ‹_›, .ofFinite _, _, invFun_surjective (f := fun r r' : A × B × C × D => decide (r = r'))
      fun r r' h => by simpa using congrFun h r'⟩
  obtain ⟨piece, quick, closed, holds⟩ := hP.exists_clauses fun y : Fin 4 × I → Bool =>
    ((letter (y ⟨0, ·⟩)).1, (letter (y ⟨1, ·⟩)).2.1, (letter (y ⟨2, ·⟩)).2.2.1, (letter (y ⟨3, ·⟩)).2.2.2)
  let matrix (x : List Bool) : CNF (Binary ℕ) := (List.range (N x)).flatMap fun k => piece x k x[k]?
  have isClosed (x) : QuantifiedFormula.IsClosed (quantifiers I (N x), matrix x) :=
    isClosed_quantifiers I (List.forall_mem_flatMap.2 fun k _ => closed x k _)
  obtain ⟨Φ,printed,spec⟩ := emit I he hN piece quick isClosed
  refine ⟨Φ,printed,fun x => ⟨(spec x).1,(spec x).2.1⟩, fun x =>
    ⟨_, (spec x).2.2.trans (Iff.trans ?_ (quantified_quantifiers onto hP.congr fun _ => false))⟩⟩
  refine encode_injective.mem_set_image.trans <| (and_iff_right (isClosed x)).trans ?_
  rw [holds_iff_quantified]
  refine iff_of_eq (congrArg (Quantified · _ _) (funext fun a => propext (Iff.trans ?_ (holds x a))))
  simp only [matrix, CNF.Holds, List.forall_mem_flatMap, List.mem_range]

#print axioms from_table

variable {Q τ : Type} [DecidableEq τ] (M : PlainMachine Q τ) {r : List Bool → ℕ}
open SizeDepth.Reduction.PlainMachine
/-- The game of `r` steps is printed as an instance of QBF, in about `r log r` pieces. -/
theorem from_machine [Finite Q] [Finite τ] (he : InTime (fun x => x) (fun x => (e x).word) T) (hr : BTime e r)
    (long : ∀ x, x.length ≤ r x) :
    ∃ Φ : List Bool → QuantifiedFormula, Printable e (fun x => (r x + 1) * (Nat.log 2 (r x) + 4)) T (fun x => encode (Φ x)) ∧
      ∀ x, (Φ x).IsClosed ∧ Ready (Φ x) ∧ (encode (Φ x) ∈ QBF ↔ M.Wins (r x) (M.initial x)) := by
  have : Nonempty (View Q τ) := ⟨M.start, fun _ => none, false⟩
  have hL : PTime e fun x => Nat.log 2 (r x) + 1 + 1 := by polytime
  obtain ⟨Φ, printed, closed, game⟩ := from_table (M.isLocal_referee hL hr) he (by polytime)
  refine ⟨Φ, (congrArg (Printable e · T fun x => encode (Φ x)) (funext fun x => by ring)).mp printed, fun x => ⟨(closed x).1, (closed x).2, ?_⟩⟩
  obtain ⟨a₀, iff⟩ := game x
  simp only [iff, ← M.accepting_iff_defends _ (long x) (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le]
  exact (M.wins_iff_quantified x (by omega) a₀).symm

#print axioms from_machine

private theorem polylog_of_bigO {f : ℕ → ℕ} (h : BigO f (Nat.log 2)) : PolylogBounded f :=
  let ⟨c, le⟩ := h
  have log : PolylogBounded (Nat.log 2) := ⟨1, by simp⟩
  (((PolylogBounded.const c).mul log).add (.const c)).mono le

private theorem quasilinear {p : ℕ → ℕ} (h : PolylogBounded p) :
    ∃ k : ℕ, BigO (fun t => (t + 1) * p t) fun t => t * Nat.log 2 t ^ k := by
  obtain ⟨k, le⟩ := h
  refine ⟨k, 2 * (k + 1), fun t => (Nat.mul_le_mul_left _ (le t)).trans ?_⟩
  rcases lt_or_ge t 2 with small | large
  · have : Nat.log 2 t ^ k ≤ 1 := by rw [Nat.log_of_lt small]; cases k <;> simp
    exact (Nat.mul_le_mul (show t + 1 ≤ 2 from small) (by omega)).trans (Nat.le_add_left ..)
  · have : 1 ≤ Nat.log 2 t ^ k := Nat.one_le_pow _ _ (Nat.log_pos Nat.one_lt_two large)
    calc (t + 1) * (Nat.log 2 t ^ k + k) ≤ 2 * t * ((k + 1) * Nat.log 2 t ^ k) := Nat.mul_le_mul (by omega) (by nlinarith)
      _ ≤ _ := le_trans (le_of_eq (by ring)) (Nat.le_add_right ..)

/-- **Lemma 9.2.** Alternating time `T` reduces to QBF in time `T · polylog T`. Every input is mapped to a closed formula. -/
theorem narrow_reduction {L : Lang} {T : ℕ → ℕ} (hL : L ∈ ATIME T) (hT : ConstructibleIn T T) (long : ∀ n, n ≤ T n) :
    ∃ (Φ : List Bool → QuantifiedFormula) (k : ℕ), (∀ x, (Φ x).IsClosed ∧ Ready (Φ x) ∧ (encode (Φ x) ∈ QBF ↔ x ∈ L)) ∧
      InTime (fun x => x) (fun x => encode (Φ x)) fun x => T x.length * Nat.log 2 (T x.length) ^ k := by
  obtain ⟨Z, c, decides⟩ := hL
  have clock := hT.inTime_length long
  have known : BTime (fun x : List Bool => enc (Binary.mk (T x.length))) fun x => T x.length := PTree.self
  obtain ⟨Φ, ⟨k, prints⟩, game⟩ := from_machine Z.plain (r := fun x => (c + 1) * (T x.length + 1)) clock (by polytime)
    fun x => (long _).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ c.succ_pos))
  obtain ⟨m, bound⟩ := quasilinear
    (p := fun t => 2 + ((c + 2) * (Nat.log 2 ((c + 1) * (t + 1)) + 4) + 1) * (enc (Binary.mk t)).size ^ k) <|
      .add (.const 2) (.mul (by fun_prop) ((polylog_of_bigO bigO_size_binary).pow k))
  refine ⟨Φ, m, fun x => ⟨(game x).1, (game x).2.1, ?_⟩, prints.mono ((bound.comp fun x : List Bool => T x.length).mono_left fun x => ?_)⟩
  · rw [(game x).2.2, ((decides x).1.of_le (by nlinarith)).wins_initial_iff, (decides x).2]
  · have le := long x.length
    dsimp only
    generalize T x.length = t at le ⊢
    generalize (enc (Binary.mk t)).size ^ k = piece, Nat.log 2 ((c + 1) * (t + 1)) + 4 = rows
    calc t + x.length + (((c + 1) * (t + 1) + 1) * rows + 1) * piece
        ≤ (t + 1) + (t + 1) + (((c + 1) * (t + 1) + (t + 1)) * rows + (t + 1)) * piece := by gcongr <;> omega
      _ = _ := by ring

#print axioms narrow_reduction
end SizeDepth.Strict
