import Size
import Retract
import LK
import Frege

/- Numerical transfers for the exact named formulas of Definition 12.5.
The hypotheses are the proof bounds in the upstream argument before
its conversion from the n parameter to a bound in terms of input size. -/
namespace Trim173.Transfer
open ProofSystems DepthHierarchy
open DepthHierarchy.Lift

theorem printed_lower (d k n : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    n^(d+1) ≤ paperSize (paper d k n) := by
  let D := k * (8*n)
  let m := D * (8*n)
  let M := 2^14 * D
  have dp : 0 < D := Nat.mul_pos hk (by omega)
  have le : n ≤ m := (show n ≤ 8*n by omega).trans (Nat.le_mul_of_pos_left _ dp)
  have enough : n ≤ rows m M :=
    (le.trans (Nat.le_mul_of_pos_left _ (show 0 < 10 * M by unfold M; positivity))).trans
      (Nat.le_succ _)
  have b := repeated_count m M n (OP m) (le.trans (order_count m)) enough d
  have up := value_count k (2^14*k) (trimmedTimes m M (OP m) d)
  exact (b.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans up)).trans
    (Nat.le_add_right _ _)

theorem two_measures {d k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    {G : CNF ℕ} {b : (paper d k n).Var → ℕ} (hg : (paper d k n).Renamed b G) :
    n^(d+1) ≤ min G.size (paperSize (paper d k n)) :=
  le_min (paper_lower d k n hn hk hg) (printed_lower d k n hn hk)

theorem fan_in {d k n e : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    {F G : CNF ℕ} {a : (separating d k n).Var → ℕ} {b : (paper d k n).Var → ℕ}
    (hf : (separating d k n).Renamed a F) (hg : (paper d k n).Renamed b G)
    (easy : ∃ L, LK.Refutation (LK.DepthFanIn d (k+1)) F L ∧ LK.size L ≤ n^(e*(d+1)))
    (hard : ∀ L, LK.Refutation (LK.DepthFanIn d k) F L → 2^n ≤ LK.size L) :
    (∃ L, LK.Refutation (LK.DepthFanIn d (k+1)) G L ∧
      LK.size L ≤ (min G.size (paperSize (paper d k n)))^e) ∧
    (∀ L, LK.Refutation (LK.DepthFanIn d k) G L → 2^n ≤ LK.size L) := by
  have eq := Sequents.attainable_sizes (separating_both d k n) hf hg d
  constructor
  · obtain ⟨L,r,small⟩ := easy
    obtain ⟨L',r',same⟩ := (eq (k+1) (LK.size L)).2.mp ⟨L,r,rfl⟩
    rw [Nat.mul_comm, Nat.pow_mul] at small
    exact ⟨L',r',same.le.trans (small.trans (Nat.pow_le_pow_left (two_measures hn hk hg) _))⟩
  · intro L r
    obtain ⟨L',r',same⟩ := (eq k (LK.size L)).2.mpr ⟨L,r,rfl⟩
    exact (hard L' r').trans same.le

theorem simulation_budget {n d e b s : ℕ} (big : 1 < s) (lower : n^d ≤ s) :
    (n^(e*d)+1)^b ≤ s^((e+1)*b) := by
  rw [Nat.pow_mul s, Nat.mul_comm e d, Nat.pow_mul n]
  apply Nat.pow_le_pow_left
  exact Nat.succ_le_of_lt ((Nat.pow_le_pow_left lower e).trans_lt
    (Nat.pow_lt_pow_right big (Nat.lt_succ_self e)))

theorem frege {d n e t : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {F G : CNF ℕ} {a : (separating (d-1) 1 n).Var → ℕ} {b : (paper (d-1) 1 n).Var → ℕ}
    (hf : (separating (d-1) 1 n).Renamed a F) (hg : (paper (d-1) 1 n).Renamed b G)
    (S : Frege.System)
    (easy : ∃ L, FregeRefutation S (d+t) F L ∧ Frege.proofSize L ≤ (n^(e*d)+1)^t)
    (hard : ∀ L, FregeRefutation S d F L → 2^n ≤ Frege.proofSize L) :
    (∃ L, FregeRefutation S (d+t) G L ∧
      Frege.proofSize L ≤ (min G.size (paperSize (paper (d-1) 1 n)))^((e+1)*t)) ∧
    (∀ L, FregeRefutation S d G L → 2^n ≤ Frege.proofSize L) := by
  have low := two_measures hn le_rfl hg
  rw [Nat.sub_add_cancel hd] at low
  have big := (hn.trans (Nat.le_self_pow (show d ≠ 0 by omega) n)).trans low
  have eq := separating_both (d-1) 1 n
  constructor
  · obtain ⟨L,r,small⟩ := easy
    obtain ⟨L',r',same⟩ := (FregeCheck.spectrum (F := S) (d := d+t) eq hf hg
      (Frege.proofSize L)).mp ⟨L,r,rfl⟩
    exact ⟨L',r',same.le.trans (small.trans (simulation_budget big low))⟩
  · intro L r
    obtain ⟨L',r',same⟩ := (FregeCheck.spectrum (F := S) (d := d) eq hf hg
      (Frege.proofSize L)).mpr ⟨L,r,rfl⟩
    exact (hard L' r').trans same.le

#print axioms printed_lower
#print axioms two_measures
#print axioms fan_in
#print axioms simulation_budget
#print axioms frege
end Trim173.Transfer
