import Correct
import Weights

/-! Machine-time proof for the printer with deleted endpoint tags.
Adapted from note 173, DepthHierarchy/Numbering.lean:87–135 (CC0).
The numbering, invariants and final lower bound here use the filtered
iteration. The input to the machine is an arbitrary triple of naturals. -/
namespace Print173
open ProofSystems Complexity DepthHierarchy DepthHierarchy.Listing

theorem polyTime_keepWord : PolyTime fun p : ℕ × Word => keepWord p.1 p.2 := by
  polytime

theorem polyTime_step : PolyTime fun p : ℕ × ℕ × Listing ℕ => step p.1 p.2.1 p.2.2 := by
  polytime [polyTime_liftedVars, polyTime_liftedClauses, polyTime_keepWord]

/-- Iterate with a uniform polynomial bound on the intermediate listings.
The weight bound alone does not control arbitrary sizes of the numeric names. -/
theorem ptime_listing {α : Type} {e : α → Tree} {d k n : α → ℕ}
    (hd : PTime e d) (hk : PTime e k) (hn : PTime e n)
    (valid : ∀ a, 2 ≤ n a ∧ 1 ≤ k a ∧ k a ≤ n a)
    (budget : PBound e fun a => n a ^ (d a + 1)) :
    PTime e fun a => output (d a) (k a) (n a) := by
  have B := budget.pow 192
  have small := SmallIf.prod (.list B (.le B)) (.list B (.prod (.le B) (.list (.const 3)
    (.prod (.le B) (.mem (PTime.const (e := e) bools))))))
  have stages : PTime e fun a => build (d a) (k a) (n a) := by
    refine PTime.iterate_of_invariant
      (f := fun a => step (shares (k a) (n a)) (height (k a) (n a))) small
      (fun a i hi => ?_) (by polytime [polyTime_step]) hd (by polytime [polyTime_ordering])
    obtain ⟨⟨_, _, lists⟩, vars, clauses⟩ := build_numbers i (k a) (n a)
    have le := build_weight (valid a).1 (valid a).2.1 (valid a).2.2 hi
    exact ⟨⟨(Nat.le_succ_of_le (Nat.le_add_right _ _)).trans le, fun v hv => (vars v hv).trans le⟩,
      (Nat.le_succ_of_le (Nat.le_add_left _ _)).trans le,
      fun c hc => ⟨(clauses c hc).1.trans le, (lists.length_clause hc).le,
        fun l hl => ⟨((clauses c hc).2 l hl).trans le, by cases l.2 <;> simp [bools]⟩⟩⟩
  polytime [polyTime_step]

theorem ptime_output {α : Type} {e : α → Tree} {d k n : α → ℕ}
    (hd : PTime e d) (hk : PTime e k) (hn : PTime e n)
    (valid : ∀ a, 2 ≤ n a ∧ 1 ≤ k a ∧ k a ≤ n a)
    (budget : PBound e fun a => n a ^ (d a + 1)) :
    PTime e fun a => (output (d a) (k a) (n a)).toCNF := by
  have recorded := ptime_listing hd hk hn valid budget
  polytime

/-- Preserve both the full variable list and every numbered clause. -/
def listing (d k n : ℕ) := output d (max k 1) (max n (max k 2))

/-- The machine can write all identifiers within the same polynomial
time budget as the projection onto the clauses. -/
theorem listing_time : PolyTimeIn (fun (d,k,n) => (emit d k n).size)
    (fun ((d,k,n) : ℕ × ℕ × ℕ) => listing d k n) := by
  let T (p : ℕ × ℕ × ℕ) := max p.2.2 (max p.2.1 2) ^ (p.1 + 1)
  have self := PTime.paddedBy_self (T := T)
  refine PolyTimeIn.of_le (T := T) ((polyTimeIn_pow_iff (by polytime) (by polytime)).2 ?_)
    fun (d,k,n) => (output_size (k := max k 1) (n := max n (max k 2))
      (by omega) (by omega) (by omega) d).1
  exact ptime_listing (e := paddedBy T) (k := fun p => max p.2.1 1)
    (n := fun p => max p.2.2 (max p.2.1 2)) self.fst (by polytime) (by polytime)
    (fun _ => by omega) (PTime.paddedBy_bound T).pbound

/-- Time measured in the input code length and the number of literal
occurrences actually printed, including on triples outside the theorem range. -/
theorem time : PolyTimeIn (fun (d,k,n) => (emit d k n).size)
    (fun ((d,k,n) : ℕ × ℕ × ℕ) => emit d k n) := by
  let T (p : ℕ × ℕ × ℕ) := max p.2.2 (max p.2.1 2) ^ (p.1 + 1)
  have self := PTime.paddedBy_self (T := T)
  refine PolyTimeIn.of_le (T := T) ((polyTimeIn_pow_iff (by polytime) (by polytime)).2 ?_)
    fun (d,k,n) => (output_size (k := max k 1) (n := max n (max k 2))
      (by omega) (by omega) (by omega) d).1
  exact ptime_output (e := paddedBy T) (k := fun p => max p.2.1 1)
    (n := fun p => max p.2.2 (max p.2.1 2)) self.fst (by polytime) (by polytime)
    (fun _ => by omega) (PTime.paddedBy_bound T).pbound

/-- With the source's unary coding of triples, the input length is controlled
by the actual printed size, even if k or n originally lay outside the range. -/
theorem input_length (d k n : ℕ) :
    codeLength (d,k,n) ≤ 6 * (emit d k n).size + 5 := by
  let N := max n (max k 2)
  have hn : 2 ≤ N := by unfold N; omega
  have hk : k ≤ N := by unfold N; omega
  have hn' : n ≤ N := by unfold N; omega
  have le : N ^ (d+1) ≤ (emit d k n).size :=
    (output_size (k := max k 1) hn (by omega) (by omega) d).1
  have low := (Nat.le_self_pow d.succ_ne_zero N).trans le
  have hd := (show d+1 < 2^(d+1) from Nat.lt_two_pow_self).trans_le
    ((Nat.pow_le_pow_left hn (d+1)).trans le)
  rw [codeLength_eq]
  change (enc d).size + ((enc k).size + (enc n).size + 1) + 1 ≤ _
  rw [size_enc_nat,size_enc_nat,size_enc_nat]
  omega

/-- One ordinary Turing machine, with an explicit polynomial in the
number of printed literal occurrences alone. -/
theorem time_in_size :
    ∃ (M : TuringMachine) (c : ℕ), M.ComputesIn
      (fun ((d,k,n) : ℕ × ℕ × ℕ) => emit d k n)
      (fun (d,k,n) => (7 * (emit d k n).size + 6)^c) := by
  obtain ⟨M,c,h⟩ := time
  refine ⟨M,c,?_⟩
  rintro ⟨d,k,n⟩
  apply (h (d,k,n)).mono
  apply Nat.pow_le_pow_left
  change codeLength (d,k,n) + (emit d k n).size + 1 ≤ 7 * (emit d k n).size + 6
  have le := input_length d k n
  omega

#print axioms polyTime_keepWord
#print axioms polyTime_step
#print axioms ptime_listing
#print axioms ptime_output
#print axioms listing_time
#print axioms time
#print axioms input_length
#print axioms time_in_size
end Print173
