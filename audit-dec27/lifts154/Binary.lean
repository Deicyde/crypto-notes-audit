import LiftBase

/-! Lifting binary price tests to the odd-cut matrix in Note 154.
Use the source's PSD rank, formulation, subadditivity and factorization
lemma. Indices I/J/E are rows, columns and sparse graph edges respectively. -/

noncomputable section
namespace MatchingSDP.Binary

open Finset Matrix
open scoped Classical

variable {I J E T : Type} {r : ℕ}

theorem add_many (U : Finset T) (A : T → Matrix I J ℝ)
    (h : ∀ t, HasPsdFactorization (A t) r) :
    HasPsdFactorization (∑ t ∈ U, A t) (#U * r) := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [sum_empty, card_empty, zero_mul]
    exact ⟨0, 0, fun _ => .zero, fun _ => .zero, by simp⟩
  | @insert t U ht ih =>
    rw [sum_insert ht, card_insert_of_notMem ht, Nat.succ_mul, Nat.add_comm]
    exact (h t).add ih

theorem one_product (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    HasPsdFactorization (of fun i j => a i * b j) 1 := by
  refine ⟨fun i => a i • 1, fun j => b j • 1, fun i => PosSemidef.one.smul (ha i),
    fun j => PosSemidef.one.smul (hb j), ?_⟩
  intro i j
  simp [mul_comm]

theorem subset_terms [Fintype E] (D : I → Finset E) (w : J → E → ℝ)
    (hw : ∀ j e, 0 ≤ w j e) :
    HasPsdFactorization (of fun i j => ∑ e ∈ D i, w j e) (Fintype.card E) := by
  let A (e : E) := of fun i j => (if e ∈ D i then (1 : ℝ) else 0) * w j e
  have hp (e : E) : HasPsdFactorization (A e) 1 :=
    one_product _ _ (fun i => by split <;> simp) (fun j => hw j e)
  have he : (∑ e, A e) = (of fun i j => ∑ e ∈ D i, w j e) := by
    ext i j
    simp [A, Matrix.sum_apply]
  simpa only [he, card_univ, Nat.mul_one] using add_many univ A hp

/-- Partition the columns by a tag and put zero columns outside each part.
There is no closedness or boundedness hypothesis on the original projection. -/
theorem partition (S : Matrix I J ℝ) (tag : J → T) (U : Finset T)
    (cover : ∀ j, tag j ∈ U)
    (part : ∀ t, HasPsdFactorization (of fun i (j : {j // tag j = t}) => S i j.1) r) :
    HasPsdFactorization S (#U * r) := by
  let A (t : T) := of fun i j => if tag j = t then S i j else 0
  have hp (t : T) : HasPsdFactorization (A t) r := by
    obtain ⟨X,Y,hX,hY,hxy⟩ := part t
    refine ⟨X, fun j => if ht : tag j = t then Y ⟨j,ht⟩ else 0, hX, ?_, ?_⟩
    · intro j
      dsimp only
      split
      · exact hY _
      · exact .zero
    · intro i j
      by_cases h : tag j = t
      · simpa [A, h] using hxy i ⟨j,h⟩
      · simp [A,h]
  have he : (∑ t ∈ U, A t) = S := by
    ext i j
    simp [A, Matrix.sum_apply, cover]
  rw [← he]
  exact add_many U A hp

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Fintype E] [Finite J]
variable {K : Set X} {α L : ℝ}

/-- One class of columns, all with the same exceptional subset H.
w is the target incidence matrix, z is the observed vector divided by B.
L and the fees are in the same units. -/
theorem one_class (form : HasFormulation K r) (D : I → Finset E)
    (w z : J → E → ℝ) (fee : J → ℝ) (H : Finset E)
    (obj : I → X →ᵃ[ℝ] ℝ) (x : J → X) (ha : α ≤ 1)
    (valid : ∀ i, ∀ y ∈ K, 0 ≤ obj i y) (mem : ∀ j, x j ∈ K)
    (eval : ∀ i j, obj i (x j) = (∑ e ∈ D i, z j e) + fee j - L)
    (nonneg : ∀ j e, 0 ≤ w j e) (fixed : ∀ j, ∀ e ∈ H, w j e = 1)
    (budget : ∀ j, fee j + ∑ e, (if e ∈ H then 0 else max (z j e - w j e) 0) ≤ L - α) :
    HasPsdFactorization (of fun i j => (∑ e ∈ D i, w j e) - α) (r + 3 + 3 * Fintype.card E) := by
  let P (j : J) (e : E) := if e ∈ H then 0 else max (z j e - w j e) 0
  let Q (j : J) (e : E) := max (w j e - z j e) 0
  let spare (j : J) := L - α - fee j - ∑ e, P j e
  let clean (i : I) := D i ∩ H = ∅
  let first (i : I) := if clean i then obj i else 0
  let left (i : I) : ℝ := if clean i then 1 else 0
  let rest (i : I) : ℝ := if clean i then 0 else ((D i ∩ H).card : ℝ) - α
  let outside (i : I) := if clean i then univ \ D i else ∅
  let inside (i : I) := if clean i then D i else ∅
  let other (i : I) := if clean i then ∅ else D i \ H
  have hfirst : ∀ i, ∀ y ∈ K, 0 ≤ first i y := by
    intro i y hy
    by_cases h : clean i
    · simpa [first,h] using valid i y hy
    · simp [first,h]
  have hspare (j : J) : 0 ≤ spare j := by
    have budget_j := budget j
    change fee j + ∑ e, P j e ≤ L - α at budget_j
    unfold spare
    linarith
  have hrest (i : I) : 0 ≤ rest i := by
    unfold rest
    split
    · exact le_rfl
    · rename_i h
      have hp : 1 ≤ (D i ∩ H).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      exact sub_nonneg.mpr (ha.trans (by exact_mod_cast hp))
  have hsum := (((((form.hasPsdFactorization first x hfirst mem).add
    (one_product left spare (fun i => by unfold left; split <;> simp) hspare)).add
    (one_product rest (fun _ : J => (1 : ℝ)) hrest (fun _ => zero_le_one))).add
    (subset_terms outside P (fun j e => by unfold P; split; exact le_rfl; exact le_max_right _ _))).add
    (subset_terms inside Q (fun _ _ => le_max_right _ _))).add (subset_terms other w nonneg)
  rw [show r + 3 + 3 * Fintype.card E = r + 1 + 1 + 1 + Fintype.card E +
    Fintype.card E + Fintype.card E by omega]
  convert hsum using 1
  ext i j
  simp only [Matrix.add_apply, of_apply]
  by_cases h : clean i
  · have adjust : (∑ e ∈ D i, w j e) =
        (∑ e ∈ D i, z j e) + (∑ e ∈ D i, Q j e) - ∑ e ∈ D i, P j e := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro e he
      have ne : e ∉ H := fun hm => by
        have he' : e ∈ D i ∩ H := mem_inter.mpr ⟨he,hm⟩
        rw [show D i ∩ H = ∅ from h] at he'
        exact notMem_empty e he'
      simp only [P, Q, ite_eq_right ne]
      rcases le_total (z j e) (w j e) with le|le
      · rw [max_eq_left (sub_nonneg.mpr le), max_eq_right (sub_nonpos.mpr le)]
        ring
      · rw [max_eq_right (sub_nonpos.mpr le), max_eq_left (sub_nonneg.mpr le)]
        ring
    have splitP := sum_sdiff (subset_univ (D i)) (f := P j)
    simp only [first, left, rest, outside, inside, other, ite_eq_left h, one_mul, zero_mul, sum_empty, eval, spare]
    linarith
  · have both : (∑ e ∈ D i ∩ H, w j e) = ((D i ∩ H).card : ℝ) := by
      calc
        _ = ∑ _e ∈ D i ∩ H, (1 : ℝ) :=
          sum_congr rfl fun e he => fixed j e (mem_inter.mp he).2
        _ = _ := by simp
    have splitW := sum_inter_add_sum_sdiff (D i) H (w j)
    simp only [first, left, rest, outside, inside, other, ite_eq_right h, show (0 : X →ᵃ[ℝ] ℝ) (x j) = 0 by rfl,
      zero_mul, mul_one, sum_empty]
    linarith

/-- A binary test on precisely the negative off-matching coordinates
controls the loss incurred by clipping them. No sign assumption on z. -/
theorem clipped_budget (w z : E → ℝ) (H : Finset E) {fee q η : ℝ}
    (hw : ∀ e, w e = 0 ∨ w e = 1)
    (fixed : ∀ e ∈ H, w e = 1)
    (cap : ∀ e, e ∉ H → w e = 1 → z e ≤ 1)
    (low : ∀ U : Finset E, -η ≤ ∑ e ∈ U, z e)
    (near : fee + ∑ e, (if w e = 0 then z e else 0) ≤ q) :
    fee + ∑ e, (if e ∈ H then 0 else max (z e - w e) 0) ≤ q + η := by
  have neg := low (univ.filter fun e => w e = 0 ∧ z e < 0)
  rw [sum_filter] at neg
  have iden : (∑ e, (if e ∈ H then 0 else max (z e - w e) 0)) =
      (∑ e, (if w e = 0 then z e else 0)) - ∑ e, (if w e = 0 ∧ z e < 0 then z e else 0) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ H
    · simp [h,fixed e h]
    rcases hw e with he|he
    · rcases lt_or_ge (z e) 0 with l|l
      · simp [h,he,l,max_eq_right l.le]
      · simp [h,he,l.not_gt,max_eq_left l]
    · simp [h,he,max_eq_right (sub_nonpos.mpr (cap e h he))]
  linarith

/-- Combine the original factorization theorem, the signed price
inequalities and a cover of the possible exceptional sets. -/
theorem price_bound (form : HasFormulation K r) (D : I → Finset E)
    (w z : J → E → ℝ) (fee : J → ℝ) (H : J → Finset E)
    (U : Finset (Finset E)) (cover : ∀ j, H j ∈ U)
    (obj : I → X →ᵃ[ℝ] ℝ) (x : J → X) (ha : α ≤ 1)
    (valid : ∀ i, ∀ y ∈ K, 0 ≤ obj i y) (mem : ∀ j, x j ∈ K)
    (eval : ∀ i j, obj i (x j) = (∑ e ∈ D i, z j e) + fee j - L)
    (binary : ∀ j e, w j e = 0 ∨ w j e = 1)
    (fixed : ∀ j, ∀ e ∈ H j, w j e = 1)
    (cap : ∀ j e, e ∉ H j → w j e = 1 → z j e ≤ 1)
    {η q β : ℝ} (room : q + η ≤ L - α)
    (low : ∀ j, ∀ T : Finset E, -η ≤ ∑ e ∈ T, z j e)
    (near : ∀ j, fee j + ∑ e, (if w j e = 0 then z j e else 0) ≤ q)
    (rank : PsdRankAtLeast (of fun i j => (∑ e ∈ D i, w j e) - α) β) :
    β ≤ ((#U * (r + 3 + 3 * Fintype.card E) : ℕ) : ℝ) := by
  apply rank
  apply partition _ H U cover
  intro t
  refine one_class (J := {j // H j = t}) form D (fun j => w j.1) (fun j => z j.1) (fun j => fee j.1) t
    obj (fun j => x j.1) ha valid (fun j => mem j.1) (fun i j => eval i j.1) ?_ ?_ ?_
  · intro j e
    rcases binary j.1 e with h|h <;> simp [h]
  · intro j
    simpa only [j.2] using fixed j.1
  · intro j
    simpa only [j.2] using (clipped_budget _ _ _ (binary j.1) (fixed j.1) (cap j.1) (low j.1) (near j.1)).trans room

variable {V : Type} [Fintype V] (Γ : SimpleGraph V)

abbrev Rows (V : Type) := {U : Finset V // Odd #U}
abbrev Cols := {M // Γ.IsPerfectMatching M}

/-- Only real graph edges are counted against the overhead. -/
def sparsify (U : Rows V) : Finset Γ.edgeSet :=
  univ.filter fun e => e.1 ∈ cut U.1

def matching (M : Cols Γ) (e : Γ.edgeSet) : ℝ := incidence M.1 e.1

theorem sparse_identity (a : ℝ) :
    (of fun U M => (∑ e ∈ sparsify Γ U, matching Γ M e) - a) =
    slackMatrix Γ (1 - a) := by
  ext U M
  have sub : M.1 ⊆ Γ.edgeSet := by
    obtain ⟨G,_,hg⟩ := M.2
    rw [← hg]
    exact G.edgeSet_subset
  let inc : Γ.edgeSet ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  have image : ((sparsify Γ U).filter fun e => e.1 ∈ M.1).map inc =
      (cut U.1).filter fun e => e ∈ M.1 := by
    ext e
    simp only [mem_map, mem_filter, sparsify, mem_univ, true_and]
    constructor
    · rintro ⟨v,⟨h₁,h₂⟩,rfl⟩
      exact ⟨h₁,h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨e,sub h₂⟩, ⟨h₁,h₂⟩, rfl⟩
  have count : (∑ e ∈ sparsify Γ U, matching Γ M e) =
      ((#((cut U.1).filter fun e => e ∈ M.1)) : ℝ) := by
    rw [← image, card_map]
    simp [matching, incidence_apply]
  simp only [slackMatrix, of_apply, count]
  ring

/-- The actual shifted matrix from Theorem 5.3(a). -/
theorem odd_price_bound (form : HasFormulation K r)
    (z : Cols Γ → Γ.edgeSet → ℝ) (fee : Cols Γ → ℝ) (H : Cols Γ → Finset Γ.edgeSet)
    (U : Finset (Finset Γ.edgeSet)) (cover : ∀ j, H j ∈ U)
    (obj : Rows V → X →ᵃ[ℝ] ℝ) (x : Cols Γ → X) (ha : α ≤ 1)
    (valid : ∀ i, ∀ y ∈ K, 0 ≤ obj i y) (mem : ∀ j, x j ∈ K)
    (eval : ∀ i j, obj i (x j) = (∑ e ∈ sparsify Γ i, z j e) + fee j - L)
    (fixed : ∀ j, ∀ e ∈ H j, matching Γ j e = 1)
    (cap : ∀ j e, e ∉ H j → matching Γ j e = 1 → z j e ≤ 1)
    {η q β : ℝ} (room : q + η ≤ L - α)
    (low : ∀ j, ∀ T : Finset Γ.edgeSet, -η ≤ ∑ e ∈ T, z j e)
    (near : ∀ j, fee j + ∑ e, (if matching Γ j e = 0 then z j e else 0) ≤ q)
    (rank : PsdRankAtLeast (slackMatrix Γ (1 - α)) β) :
    β ≤ ((#U * (r + 3 + 3 * Fintype.card Γ.edgeSet) : ℕ) : ℝ) := by
  rw [← sparse_identity] at rank
  refine price_bound form (sparsify Γ) (matching Γ) z fee H U cover obj x ha valid mem eval
    ?_ fixed cap room low near rank
  intro j e
  simp only [matching, incidence_apply]
  split <;> simp

#print axioms add_many
#print axioms one_product
#print axioms subset_terms
#print axioms partition
#print axioms one_class
#print axioms clipped_budget
#print axioms price_bound
#print axioms sparse_identity
#print axioms odd_price_bound

end MatchingSDP.Binary
end
