import Budget
import Sharp
import Transfer

/- Both size conventions fit the original budget even when the native
numbering is chosen arbitrarily and has no duplicate triples. -/
namespace Trim173.Bounds
open ProofSystems DepthHierarchy
open DepthHierarchy.Lift

theorem native (d k n : ℕ) (hk : 1 ≤ k) :
    Nat.card (separating d k n).Var ≤ Nat.card (separating d k n).Clause := by
  have big : 2 ≤ rows k (2^14*k) :=
    Nat.succ_le_succ (show 0 < 10 * (2^14*k) * k by positivity)
  exact var_le_clause _ k (rows k (2^14*k)) hk big

theorem printed (d k n : ℕ) (hk : 1 ≤ k) :
    Nat.card (paper d k n).Var ≤ Nat.card (paper d k n).Clause := by
  let m := k * (8*n) * (8*n)
  let M := 2^14 * (k*(8*n))
  let A := trimmedTimes m M (OP m) d
  have big : 2 ≤ rows k (2^14*k) :=
    Nat.succ_le_succ (show 0 < 10 * (2^14*k) * k by positivity)
  exact (Retract.one A k (2^14*k)).counts.1.trans
    (var_le_clause A k (rows k (2^14*k)) hk big)

theorem own_size {A : ThreeCNF} (unique : Function.Injective A.clause)
    (few : Nat.card A.Var ≤ Nat.card A.Clause) {F : CNF ℕ} {name : A.Var → ℕ}
    (h : A.Renamed name F) : 3 * paperSize A ≤ 2 * F.size := by
  have le := (Count.exact_count unique h).symm.le.trans (List.toFinset_card_le F)
  rw [lengths h]
  unfold paperSize
  omega

theorem interval (d k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    {F : CNF ℕ} {name : (separating d k n).Var → ℕ}
    (h : (separating d k n).Renamed name F) :
    n^(d+1) ≤ paperSize (paper d k n) ∧ 3 * paperSize (paper d k n) ≤ 2 * F.size := by
  have up := own_size (Gap.full_unique d k n hk) (native d k n hk) h
  obtain ⟨v,c⟩ := (Retract.actual d k n).counts
  exact ⟨Transfer.printed_lower d k n hn hk,
    (Nat.mul_le_mul_left 3 (Nat.add_le_add v c)).trans up⟩

theorem inherited_budget (d k n N : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    {F : CNF ℕ} {name : (separating d k n).Var → ℕ}
    (h : (separating d k n).Renamed name F) (fits : F.size ≤ N) :
    paperSize (paper d k n) ≤ N := by
  have up := (interval d k n hk hn h).2
  omega

#print axioms native
#print axioms printed
#print axioms own_size
#print axioms interval
#print axioms inherited_budget
end Trim173.Bounds
