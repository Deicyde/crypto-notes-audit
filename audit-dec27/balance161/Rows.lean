import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-! Count the small blocks and complete them to disjoint equal rows. -/
namespace BalancedAudit
open Finset
variable {n k T r : ℕ}

abbrev Family (n t : ℕ) := Fin t → Finset (Fin n)
abbrev Apart (B : Family n T) := Pairwise fun i j => Disjoint (B i) (B j)

theorem small_rows (B : Family n T) (disj : Apart B)
    (many : k + n / (r+1) ≤ T) :
    ∃ e : Fin k ↪ Fin T, ∀ i, (B (e i)).card ≤ r := by
  classical
  let S := univ.filter (fun i => (B i).card ≤ r)
  have big (i) (hi : i ∈ Sᶜ) : r + 1 ≤ (B i).card := by
    simpa [S, Nat.succ_le_iff] using hi
  have count : Sᶜ.card ≤ n / (r+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2
    calc
      _ = ∑ _i ∈ Sᶜ, (r+1) := by simp
      _ ≤ ∑ i ∈ Sᶜ, (B i).card := sum_le_sum big
      _ = (Sᶜ.biUnion B).card := (card_biUnion (fun _ _ _ _ ne => disj ne)).symm
      _ ≤ n := by simpa using card_le_univ (Sᶜ.biUnion B)
  rw [Finset.card_compl, Fintype.card_fin] at count
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card ↥S by simp; omega)
  exact ⟨e.trans (Function.Embedding.subtype _), fun i => (mem_filter.mp (e i).2).2⟩

theorem fill (B : Family n k) (disj : Apart B)
    (small : ∀ i, (B i).card ≤ r) (room : k*r ≤ n) :
    ∃ C : Family n k, Apart C ∧ (∀ i, B i ⊆ C i) ∧ ∀ i, (C i).card = r := by
  classical
  let ok := fun C : Family n k => Apart C ∧ (∀ i, B i ⊆ C i) ∧ ∀ i, (C i).card ≤ r
  let score := fun C : Family n k => ∑ i, (C i).card
  obtain ⟨C, hc, maximal⟩ := exists_max_image (univ.filter ok) score
    ⟨B, mem_filter.mpr ⟨mem_univ _, disj, fun _ => Subset.rfl, small⟩⟩
  obtain ⟨pair, sub, bound⟩ := (mem_filter.mp hc).2
  refine ⟨C, pair, sub, fun i => ?_⟩
  by_contra neq
  have short := lt_of_le_of_ne (bound i) neq
  have holes : (univ.biUnion C).card < n := by
    apply lt_of_lt_of_le _ room
    rw [card_biUnion (fun _ _ _ _ ne => pair ne)]
    have less := sum_lt_sum (s := univ) (f := fun j => (C j).card) (g := fun _ => r)
      (fun j _ => bound j) ⟨i, mem_univ _, short⟩
    simpa using less
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a ∉ univ.biUnion C := by
    by_contra! all
    rw [show univ.biUnion C = univ from eq_univ_of_forall all, card_univ, Fintype.card_fin] at holes
    exact (lt_irrefl n) holes
  have fresh (j) : a ∉ C j := fun h => ha (mem_biUnion.mpr ⟨j, mem_univ _, h⟩)
  let D : Family n k := fun j => if j = i then insert a (C j) else C j
  have larger (j) : C j ⊆ D j := by dsimp [D]; split <;> simp
  have legal : ok D := by
    refine ⟨fun j l ne => ?_, fun j => (sub j).trans (larger j), fun j => ?_⟩
    · by_cases hj : j = i
      · have hl : l ≠ i := fun e => ne (hj.trans e.symm)
        simpa only [D, ite_eq_left hj, ite_eq_right hl, disjoint_insert_left] using And.intro (fresh l) (pair ne)
      · by_cases hl : l = i
        · simpa only [D, ite_eq_right hj, ite_eq_left hl, disjoint_insert_right] using And.intro (fresh j) (pair ne)
        · simpa only [D, ite_eq_right hj, ite_eq_right hl] using pair ne
    · by_cases hj : j = i
      · subst j
        simpa [D, fresh] using (show (C i).card + 1 ≤ r from short)
      · simpa [D, hj] using bound j
  have inc : score C < score D := by
    refine sum_lt_sum (fun j _ => card_le_card (larger j)) ⟨i, mem_univ _, ?_⟩
    simp [D, fresh]
  exact inc.not_ge (maximal D (mem_filter.mpr ⟨mem_univ _, legal⟩))

theorem selection (B : Family n T) (disj : Apart B) (hk : 0 < k)
    (many : 2*k-1 ≤ T) :
    ∃ (e : Fin k ↪ Fin T) (C : Family n k),
      Apart C ∧ (∀ i, B (e i) ⊆ C i) ∧ ∀ i, (C i).card = n/k := by
  have cap : n / (n/k+1) < k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _), Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  obtain ⟨e, he⟩ := small_rows (k := k) (r := n/k) B disj (by omega)
  obtain ⟨C, hC⟩ := fill (fun i => B (e i)) (fun _ _ ne => disj (e.injective.ne ne)) he (Nat.mul_div_le n k)
  exact ⟨e, C, hC⟩

#print axioms small_rows
#print axioms fill
#print axioms selection
end BalancedAudit
