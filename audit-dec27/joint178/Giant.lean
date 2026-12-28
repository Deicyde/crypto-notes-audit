import Run178

/- Adapted from Note 178, GraphIsomorphism/Luks/OneNode.lean (209–226, 244–261).
   A verified OneGiant already bounds the whole ground set by the trial parameter.
   The query solver therefore needs to cover d, independently of the thickness. -/

noncomputable section

namespace GraphIsomorphism.Luks

open Complexity Equiv PermGroups Pointwise

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (L a)]

namespace Running

variable {R : ∀ a, Run (Perm (V a)) (Ω a)} {c : ℕ} {d t query : α → ℕ} (run : Running O e L R c d t query)
  {I : ∀ a, Instance (V a) (Ω a) (L a)} {chain : ∀ a, List (Labels (Ω a))}

include run

variable {f : ∀ a, Labels (Ω a)} {X : α → Type} [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)]
  [∀ a, MulAction (Perm (V a)) (X a)] {parts : ∀ a, Finset (Finset (X a))}

section
variable (hI : PTime e I) (hchain : PTime e fun a => f a :: chain a)
  (node : ∀ a, IsNode (R a) (I a).group (I a).window (f a :: chain a))
  (giant : ∀ a, OneGiant (d a) (I a).group (blocks (I a).window (f a)) (parts a))

include hI hchain node giant

/-- Theorem 10.2 with one part. The coset intersection takes place in `S₂`, and is trivial. -/
theorem deduce_of_budget (schreier : Schreier) (act : PAct e V X) (hparts : PTime e parts)
    (fits : ∀ a, d a ≤ t a) :
    Finds O e (fun a => (d a ^ (c + 8)) ^ 4 * (2 * ((query a + 1) * kernelRate c (d a) (I a).window (f a :: chain a)) *
        weight (d a ^ (c + 8)) (I a).group (I a).window) + query a)
      fun a => Sum.elim (fun C : Set (Perm (V a)) => C = (I a).solution)
        fun C : Perm (V a) × Subgroup (Perm (V a)) => Narrows (I a) (ground (parts a)) C.1 C.2 := by
  have setting := run.giantCase hI hchain node giant act hparts
  have time : PBound e fun a => (ground (parts a)).card ^ lg (ground (parts a)).card :=
    setting.time.of_le fun a => Nat.pow_le_pow_right (Nat.zero_lt_of_lt (giant a).eight_le)
      (lg_mono (((giant a).card_le_card (node a).invariant_blocks).trans card_blocks_le))
  have trivial : Intersects O e (fun a => {z // z ∈ ground (parts a)}) (fun a => (2 * (parts a).card).factorial)
      fun _ => 0 :=
    PTime.computes (.inter_of_ncard (by polytime) (by polytime) (fun p => p.2.1)
      ((PBound.const 2).of_le fun p => p.2.2.2.1.trans_eq (by dsimp only; rw [(giant _).one]; rfl)))
  exact (deduction schreier setting time run.oracle
    (fun a Δ hΔ => (Finset.card_le_card (subset_ground hΔ)).trans ((giant a).card_le.trans (fits a))) trivial
    fun a => .inl (giant a).one).mono fun a => by simp [(giant a).one]

/-- **Step 5 of Algorithm 11.6.** The price of a node pays for one deduction and for the coset that it leaves. -/
theorem at_giant_of_budget (schreier : Schreier) (act : PAct e V X) (hparts : PTime e parts)
    (fits : ∀ a, d a ≤ t a) :
    Computes O e (fun a => price c (d a) (query a + 1) (I a) (f a :: chain a) - 1) fun a => (I a).solution := by
  have run' := run.pull (e' := sub (ext e fun a => Perm (V a) × Subgroup (Perm (V a)))
    fun p => Narrows (I p.1) (ground (parts p.1)) p.2.1 p.2.2) (fun p => p.1.1) PTree.self.fst
  have rest := run'.narrowed (I := fun p => I p.1.1) (hI.pull _ PTree.self.fst) (hchain.pull _ PTree.self.fst)
    (fun p => node p.1.1) (fun p => giant p.1.1) (g := fun p => p.1.2.1) (H := fun p => p.1.2.2) (by polytime)
    (by polytime) fun p => p.2
  refine ((run.deduce_of_budget hI hchain node giant schreier act hparts fits).either
    (c' := fun a => (query a + 1) * (excess (d a) (I a).group (I a).window (f a :: chain a) *
      (d a ^ (c + 8)) ^ scale (I a).window (f a :: chain a)) * weight (d a ^ (c + 8)) (I a).group (I a).window)
    (Computes.congr (f := fun p => p.1.2) (PTime.computes (by polytime)) fun p => p.2.symm) rest).mono fun a => ?_
  obtain ⟨s, eq⟩ := Nat.exists_eq_add_of_le' (node a).six_le_scale
  rw [price, rate, kernelRate, eq, Nat.add_sub_cancel]
  refine Nat.le_sub_one_of_lt (deduction_affordable ?_ (run.pos a 3) (weight_pos (run.pos ..) (node a).nonempty))
  exact (Nat.mul_le_mul_right _ (run.two a)).trans ((pow_succ' ..).ge.trans
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (run.two a)) (by omega)))

end

#print axioms deduce_of_budget
#print axioms at_giant_of_budget

end Running
end GraphIsomorphism.Luks
end
