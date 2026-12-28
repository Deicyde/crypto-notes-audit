
/-! Recheck the downstream budgets with erasure avoidance alone.
Adapted from the pinned RecoverySets, NormalForm, FiniteField and AnyField proofs.
Theorems 6.8 and 11.1 are hypotheses in the final two implications. -/
namespace Revisit205
open Finset Function ThreeQueryLCC
variable {ι F : Type} [Field F] [Fintype ι] [DecidableEq ι] {q : ℕ} {ρ : ℝ}

theorem packing {C : LinearCode F ι} (a : avoids C q ⌊ρ * Fintype.card ι⌋₊)
    {i : ι} (hi : ∃ x ∈ C, x i ≠ 0) :
    ∃ M : Finset (Finset ι), ρ * Fintype.card ι < q * M.card ∧
      (∀ Q ∈ M, ∀ Q' ∈ M, Q ≠ Q' → Disjoint Q Q') ∧
      ∀ Q ∈ M, Q.card ≤ q ∧ formula C i Q := by
  classical
  obtain ⟨M, ⟨disjoint, recovers⟩, largest⟩ := Set.exists_max_image
    {M : Finset (Finset ι) | (∀ Q ∈ M, ∀ Q' ∈ M, Q ≠ Q' → Disjoint Q Q') ∧
      ∀ Q ∈ M, Q.card ≤ q ∧ formula C i Q} Finset.card (Set.toFinite _) ⟨∅, by simp⟩
  have union : #(M.biUnion id) ≤ q * #M :=
    (card_biUnion_le_card_mul _ _ _ fun Q hQ => (recovers Q hQ).1).trans_eq (mul_comm _ _)
  refine ⟨M,?_, disjoint, recovers⟩
  by_contra! small
  have cap : (#(M.biUnion id) : ℝ) ≤ ρ * Fintype.card ι :=
    (show (#(M.biUnion id) : ℝ) ≤ q * (#M : ℝ) by exact_mod_cast union).trans small
  obtain ⟨Q,size,clear,form⟩ := a i _ (Nat.le_floor cap)
  have apart (R) (hR : R ∈ M) : Disjoint Q R := clear.mono_right (subset_biUnion_of_mem id hR)
  have new : Q ∉ M := fun hQ => by
    obtain ⟨x,hx,ne⟩ := hi
    obtain ⟨_,hc⟩ := form
    simp [hc x hx, show Q = ∅ from disjoint_self.mp (apart Q hQ)] at ne
  have := largest (insert Q M) ⟨by grind [Disjoint.symm],
    (forall_mem_insert _ _ _).mpr ⟨⟨size,form⟩,recovers⟩⟩
  simp [new] at this

theorem normal {n : ℕ} {C : LinearCode F (Fin n)}
    (a : avoids C 3 ⌊ρ * n⌋₊) (_hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (N m : ℕ) (v : Fin N → Fin C.dim → F), n ≤ N ∧ N ≤ 3 * n ∧ ρ / 5 * N ≤ m ∧
      Submodule.span F (Set.range v) = ⊤ ∧ HasTriples (⊤ : Subgroup Fˣ) v m := by
  obtain ⟨v, spans, mem⟩ := ThreeQueryLCC.Linear.exists_columns C
  let m := ⌈ρ * n / 3⌉₊
  have large : ρ * n / 3 ≤ m := Nat.le_ceil _
  have small : m ≤ n := Nat.ceil_le.mpr (by nlinarith [n.cast_nonneg (α := ℝ)])
  let e : Fin (n + m * 2) ≃ Fin n ⊕ Fin m × Fin 2 := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨n + m * 2, m, _, by omega, by omega, by push_cast; nlinarith [m.cast_nonneg (α := ℝ)], ?_,
    (ThreeQueryLCC.Linear.hasTriples_pad (v := v) fun i hi => ?_).reindex e⟩
  · exact eq_top_mono (Submodule.span_mono (Set.range_subset_iff.mpr fun j => ⟨e.symm (.inl j), by simp⟩)) spans
  · have row (k) : (fun j => v j k) ∈ C := (mem _).mpr ⟨Pi.single k 1, by simp⟩
    obtain ⟨k, hk⟩ := ne_iff.mp hi
    obtain ⟨M, many, disjoint, recovers⟩ := packing (ρ := ρ) (q := 3) (C := C)
      (by simpa using a) (i := i) ⟨_, row k, hk⟩
    have enough : m ≤ #M := Nat.ceil_le.mpr (by simp at many; linarith)
    obtain ⟨Q⟩ : Nonempty (Fin m ↪ M) := Embedding.nonempty_of_card_le (by simpa using enough)
    refine ⟨fun t => Q t, fun s t ne => disjoint _ (Q s).2 _ (Q t).2 fun eq => ne (Q.injective (Subtype.ext eq)),
      fun t => ?_⟩
    obtain ⟨size, c, hc⟩ := recovers _ (Q t).2
    exact ⟨size, c, funext fun k => by simpa using hc _ (row k)⟩

theorem any_transfer {n : ℕ} {C : LinearCode F (Fin n)}
    (rank : ∀ {N k m : ℕ} {δ : ℝ} {v : Fin N → Fin k → F},
      Submodule.span F (Set.range v) = ⊤ → HasTriples (⊤ : Subgroup Fˣ) v m →
      4 ≤ N → 0 < δ → δ * N ≤ m → k ≤ 4020 / δ * log₂ N ^ 3 * log₂ (log₂ N))
    (a : avoids C 3 ⌊ρ * n⌋₊) (four : 4 ≤ n) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    C.dim ≤ 321600 / ρ * log₂ n ^ 3 * log₂ (log₂ n) := by
  obtain ⟨N,m,v,longer,shorter,hm,span,triples⟩ := normal a hρ hρ1
  have two (j : ℕ) (hj : 4 ≤ j) : 2 ≤ log₂ j :=
    mod_cast (Real.le_logb_iff_pow_le (k := 2) (x := j) one_lt_two (by positivity)).mpr (mod_cast hj)
  have logle {x y : ℝ} (k : ℕ) (hx : 0 < x) (h : x ≤ y ^ k) : log₂ x ≤ k * log₂ y :=
    (Real.logb_le_logb_of_le one_lt_two hx h).trans_eq (Real.logb_pow ..)
  have two' := two N (four.trans longer)
  have one' := Real.one_le_logb one_lt_two two'
  have base := two n four
  have inner : log₂ N ≤ 2 * log₂ n := logle 2 (by exact_mod_cast (show 0 < N by omega)) (by norm_cast; nlinarith)
  have outer : log₂ (log₂ N) ≤ 2 * log₂ (log₂ n) := logle 2 (by linarith) (by nlinarith)
  calc (C.dim : ℝ) ≤ 4020 / (ρ / 5) * log₂ N ^ 3 * log₂ (log₂ N) :=
        rank span triples (four.trans longer) (by positivity) hm
    _ ≤ 4020 / (ρ / 5) * (2 * log₂ n) ^ 3 * (2 * log₂ (log₂ n)) := by gcongr
    _ = _ := by field_simp; ring

open scoped Classical in
theorem finite_transfer [Fintype F] {n : ℕ} {C : LinearCode F (Fin n)}
    (rank : ∀ {N k m : ℕ} [Nonempty (Fin N)] {δ : ℝ} {v : Fin N → Fin k → F},
      HasTriples (⊤ : Subgroup Fˣ) v m → Submodule.span F (Set.range v) = ⊤ →
      0 < δ → δ * Fintype.card (Fin N) ≤ m →
      Module.finrank F (Fin k → F) ≤ (12 * Fintype.card (⊤ : Subgroup Fˣ) *
        log₂ (Fintype.card (⊤ : Subgroup Fˣ) * Fintype.card (Fin N)) ^ 2 + 4) / δ)
    (a : avoids C 3 ⌊ρ * n⌋₊) (hn : 2 ≤ n) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    C.dim ≤ 1000 * Fintype.card F / ρ * log₂ n ^ 2 := by
  classical
  have n2 : (2 : ℝ) ≤ n := mod_cast hn
  have log : 1 ≤ log₂ n := Real.one_le_logb one_lt_two n2
  have field : (1 : ℝ) ≤ Fintype.card F := mod_cast Fintype.card_pos
  have large : Fintype.card F ≤ Fintype.card F * log₂ n ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ log)
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  obtain big | small := le_total n (Fintype.card F)
  · have : (C.dim : ℝ) ≤ Fintype.card F := mod_cast C.dim_le_card.trans (by simpa using big)
    nlinarith
  obtain ⟨N,m,v,lower,upper,hm,spans,triples⟩ := normal a hρ hρ1
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have bound := rank (δ := ρ / 5) triples spans (by positivity) (by simpa using hm)
  have units : Fintype.card (⊤ : Subgroup Fˣ) ≤ Fintype.card F := by simp [Fintype.card_units]
  have one : 1 ≤ Fintype.card (⊤ : Subgroup Fˣ) * N := Nat.mul_pos Fintype.card_pos (by omega)
  have size : Fintype.card (⊤ : Subgroup Fˣ) * N ≤ n ^ 4 :=
    (Nat.mul_le_mul (units.trans small) (upper.trans (Nat.mul_le_mul_right n (show 3 ≤ n * n by nlinarith)))).trans_eq
      (by ring)
  have logs : log₂ (Fintype.card (⊤ : Subgroup Fˣ) * N) ^ 2 ≤ log₂ (n ^ 4) ^ 2 :=
    pow_le_pow_left₀ (Real.logb_nonneg one_lt_two (mod_cast one))
      (Real.logb_le_logb_of_le one_lt_two (mod_cast one) (mod_cast size)) 2
  have := mul_le_mul (Nat.cast_le (α := ℝ).mpr units) logs (sq_nonneg _) (by positivity)
  rw [Real.logb_pow] at this
  rw [Module.finrank_fin_fun, Fintype.card_fin, le_div_iff₀ (by positivity)] at bound
  push_cast at this
  linarith

#print axioms packing
#print axioms normal
#print axioms any_transfer
#print axioms finite_transfer
end Revisit205
