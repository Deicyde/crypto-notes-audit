import Results
import Time

/- Instantiate the comparison with a single total printer. The last
four statements are the original propositions from the pinned source. -/
namespace Print173
open ProofSystems Complexity DepthHierarchy DepthHierarchy.Listing Trim173

theorem emit_eq {k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (d : ℕ) :
    emit d k n = (output d k n).toCNF := by
  unfold emit
  rw [show max k 1 = k by omega, show max n (max k 2) = n by omega]

theorem spec : Specification emit := by
  constructor
  · intro d k n hn hk hkn
    rw [emit_eq hn hk hkn]
    obtain ⟨a,_,h⟩ := (output_numbers d k n).lists
    exact ⟨a,h.renamed⟩
  · intro d k n hn hk hkn
    rw [emit_eq hn hk hkn]
    exact (output_size hn hk hkn d).2

theorem fan_on_output :
    ∃ c, 0 < c ∧ ∀ d k n, 2 ≤ n → 1 ≤ k → k ≤ n → Fan emit c d k n := spec.fan

theorem depth_on_output : DepthWitness emit := spec.depth
theorem res_on_output : ResWitness emit := spec.res
theorem frege_on_output : FregeWitness emit := spec.frege

theorem fanIn_separation : FanInSeparation := by
  obtain ⟨c,_,fan⟩ := fan_on_output
  refine ⟨c,emit,time,fun d k n hn hk hkn => ?_⟩
  have h := fan d k n hn hk hkn
  obtain ⟨L,R,b⟩ := h.easy
  exact ⟨h.three,h.large.trans h.le,h.small,⟨L,R,b.trans (Nat.pow_le_pow_left h.le _)⟩,h.hard⟩

theorem depth_separation : DepthSeparation := by
  obtain ⟨c,δ,pos,depth⟩ := depth_on_output
  refine ⟨c,δ,pos,fun d N hd hN => ?_⟩
  obtain ⟨n,_,three,_,small,easy,hard⟩ := depth d N hd hN
  exact ⟨emit (d-1) n n,three,small,easy,hard⟩

theorem res_separation : ResSeparation := by
  obtain ⟨c,res⟩ := res_on_output
  exact ⟨c, fun k n hn hk hkn => ⟨emit 0 k n,res k n hn hk hkn⟩⟩

theorem frege_separation : FregeSeparation := by
  refine ⟨fun d n => emit (d-1) 1 n, fun F hF => ?_⟩
  obtain ⟨c,frege⟩ := frege_on_output F hF
  refine ⟨c, fun d n hd hn => ?_⟩
  obtain ⟨sizes,⟨L,R,b⟩,hard⟩ := frege d n hd hn
  have small := sizes.small
  rw [Nat.sub_add_cancel hd] at small
  exact ⟨sizes.three,small,⟨L,R,b.trans (Nat.pow_le_pow_left sizes.le _)⟩,hard⟩

#print axioms emit_eq
#print axioms spec
#print axioms fan_on_output
#print axioms depth_on_output
#print axioms res_on_output
#print axioms frege_on_output
#print axioms fanIn_separation
#print axioms depth_separation
#print axioms res_separation
#print axioms frege_separation
end Print173
