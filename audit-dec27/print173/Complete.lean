import Actual

/- The finite ordered variable set is part of the written input.
Print it as well as the list of clauses, with their labels. -/
namespace Print173
open ProofSystems DepthHierarchy DepthHierarchy.Listing Complexity Trim173

theorem listing_spec (d k n : ℕ) :
    (listing d k n).Numbers (paper d (max k 1) (max n (max k 2))) ∧
    Unique (listing d k n) ∧ (listing d k n).weight = measure d k n + 1 ∧
    (listing d k n).toCNF = emit d k n ∧ (listing d k n).toCNF.Nodup := by
  have h := output_numbers d (max k 1) (max n (max k 2))
  have u := (finished d (max k 1) (max n (max k 2))).2
  exact ⟨h,u,(u.counts h).2.2.1,rfl,(u.minimum h (Gap.paper_unique _ _ _ (by omega))).1⟩

theorem listing_machine :
    ∃ (M : TuringMachine) (c : ℕ), M.ComputesIn
      (fun ((d,k,n) : ℕ × ℕ × ℕ) => listing d k n)
      (fun (d,k,n) => (21 * measure d k n + 6)^c) := by
  obtain ⟨M,c,h⟩ := listing_time
  refine ⟨M,c,?_⟩
  rintro ⟨d,k,n⟩
  apply (h (d,k,n)).mono
  apply Nat.pow_le_pow_left
  change codeLength (d,k,n) + (emit d k n).size + 1 ≤ 21 * measure d k n + 6
  have := (comparison d k n).2
  have := input_length d k n
  omega

theorem valid_listing (d k n : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (listing d k n).Numbers (paper d k n) ∧ (listing d k n).weight = paperSize (paper d k n) + 1 := by
  obtain ⟨names,_,size,_,_⟩ := listing_spec d k n
  unfold measure at size
  rw [show max k 1 = k by omega, show max n (max k 2) = n by omega] at names size
  exact ⟨names,size⟩

/-- One printer for every parameter and all four separation witnesses.
The Frege system is chosen only after the family is fixed. -/
theorem joint :
    (∃ (M : TuringMachine) (c : ℕ), M.ComputesIn
      (fun ((d,k,n) : ℕ × ℕ × ℕ) => listing d k n)
      (fun (d,k,n) => (21 * measure d k n + 6)^c)) ∧
    (∃ c, 0 < c ∧ ∀ d k n, 2 ≤ n → 1 ≤ k → k ≤ n →
      (listing d k n).Numbers (paper d k n) ∧
      (listing d k n).weight = paperSize (paper d k n) + 1 ∧
      (listing d k n).toCNF = emit d k n ∧ (emit d k n).Nodup ∧ Fan emit c d k n) ∧
    DepthWitness emit ∧ ResWitness emit ∧ FregeWitness emit := by
  obtain ⟨c,hc,h⟩ := fan_on_output
  refine ⟨listing_machine, ⟨c,hc,?_⟩,depth_on_output,res_on_output,frege_on_output⟩
  intro d k n hn hk hkn
  obtain ⟨good,sz⟩ := valid_listing d k n hn hk hkn
  exact ⟨good,sz,rfl,(listing_spec d k n).2.2.2.2,h d k n hn hk hkn⟩

#print axioms listing_spec
#print axioms listing_machine
#print axioms valid_listing
#print axioms joint
end Print173
