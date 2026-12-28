import Probe

/-! A checked alternative to Luks/Choice.lean in Note 178 (CC0).
The outer right summand requests assistance. Its witness rules out
a good trial. The inner sum is exactly the original NextStep. -/
noncomputable section

namespace GraphIsomorphism.Luks

open Complexity Equiv PermGroups Pointwise

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] {R : ∀ a, Run (Perm (V a)) (Ω a)} {G : ∀ a, Subgroup (Perm (V a))}
  {W : ∀ a, Finset (Ω a)} {f : ∀ a, Labels (Ω a)} {chain : ∀ a, List (Labels (Ω a))} {c : ℕ} {d : α → ℕ}

variable (hΩ : Listed e Ω) (act : PAct e V Ω) (hG : PTime e G) (hW : PTime e W) (hf : PTime e f)
  (hchain : PTime e chain) (hd : PTime e d) (node : ∀ a, IsNode (R a) (G a) (W a) (f a :: chain a))
  {good : α → Prop} (tame : ∀ a, good a → Tame c (d a) (Fintype.card (Ω a)) (induced (G a) (blocks (W a) (f a))))

include hΩ act hG hW hf hchain hd node tame

/-- The frame test has already passed. The unary threshold is therefore
polynomially bounded before we ask whether the induced group is small. -/
theorem tryFrame (two : ∀ a, 2 ≤ d a)
    (time : PBound e fun a => d a ^ lg (Fintype.card (Ω a)))
    {F : ∀ a, Finset (Finset (Finset (Finset (Ω a))))}
    (hF : PTime e F) (frame : ∀ a, IsFrame (d a) (G a) (blocks (W a) (f a)) (F a)) :
    Finds O e (fun _ => 0) fun a =>
      Sum.elim (NextStep (R a) c (d a) (G a) (W a) (f a) (chain a))
        (fun _ : Unit => ¬good a) := by
  have count (a) : (F a).card ≤ Nat.log 2 (blocks (W a) (f a)).card := by
    obtain ⟨q,_,hq,size,_⟩ := (frame a).values
    exact (Nat.le_mul_of_pos_right _ (Nat.log_pos one_lt_two hq)).trans size
  have group := PTime.induced act.finset.finset.finset hG hF fun a => (frame a).giant.invariant
  have kernel := PTime.fixing_of_invariant act.finset.finset.finset hG hF fun a =>
    (frame a).giant.invariant
  have bound : PTime e fun a => d a ^ (c * ((F a).card - 1)) :=
    .powNat hd (by polytime) ((time.pow c).of_le fun a => by
      rw [← pow_mul']
      refine Nat.pow_le_pow_right (Nat.zero_lt_of_lt (two a)) (Nat.mul_le_mul_left c ?_)
      exact (Nat.sub_le _ _).trans ((count a).trans
        (Nat.le_succ_of_le (Nat.log_mono_right card_blocks_le))))
  refine .branch (fun a => (F a).card = 1) (by polytime) ?_ ?_
  · exact ⟨fun p => .inl (.inr (F p.1)), PTime.computes (by polytime),
      fun p => (node p.1).oneGiant (frame p.1) p.2⟩
  refine .branch _ ((PDec.order_le group bound).pull _ ptree_sub) ?_ ?_
  · refine ⟨fun p => .inl (.inl (fixing (G p.1.1) (F p.1.1),
        ((sorted (F p.1.1)).map fun Γ => merge (W p.1.1) (f p.1.1) fun β =>
          Γ.filter fun X => β ∈ X) ++ f p.1.1 :: chain p.1.1)),
      PTime.computes (by polytime), fun ⟨⟨a,notOne⟩,small⟩ => ?_⟩
    have pos := Finset.card_pos.2 (frame a).nonempty
    exact (node a).product (frame a) (by omega) small (fun _ => mem_sorted) (length_sorted _)
  · refine ⟨fun _ => .inr (), PTime.computes (by polytime), fun ⟨⟨a,_⟩,large⟩ => ?_⟩
    intro valid
    apply large
    have few := (count a).trans ((Nat.log_le_self ..).trans card_blocks_le)
    have inv := (node a).invariant_blocks
    have ord := (tame a valid).order _ (induced (G a) (F a))
      (isSection_induced_induced le_rfl inv fun g hg Γ hΓ =>
        MulAction.mem_stabilizer_finset'.2 fun X hX => by rwa [smul_star_eq (frame a) hg hΓ hX])
    rw [Nat.card_eq_finsetCard] at ord
    exact ord few

/-- Compute a candidate unconditionally and test it on the actual action.
Only inputs where that test passed reach the order computation above. -/
theorem trySearch (two : ∀ a, 2 ≤ d a)
    (time : PBound e fun a => d a ^ lg (Fintype.card (Ω a)))
    (cameron : ∀ a, good a → ∃ k j r,
      k ≤ d a ∧ Nonempty (Naming (G a) (blocks (W a) (f a)) k j r)) :
    Finds O e (fun _ => 0) fun a =>
      Sum.elim (NextStep (R a) c (d a) (G a) (W a) (f a) (chain a))
        (fun _ : Unit => ¬good a) := by
  have hB : PTime e fun a => blocks (W a) (f a) := by polytime
  obtain ⟨F,hF,frame⟩ := probe_frame act.finset hd hG hB
    (fun a => ((node a).proper _ _ rfl).trans card_blocks.ge)
    (fun a => (node a).invariant_blocks)
  refine .branch _ (pdec_isFrame act.finset hd hG hB hF) ?_ ?_
  · exact tryFrame (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) (fun p => node p.1) (fun p => tame p.1)
      (fun p => two p.1) (time.pull _ ptree_sub) hF.restrict (fun p => p.2)
  · exact ⟨fun _ => .inr (), PTime.computes (by polytime),
      fun p valid => p.2 (frame p.1 (cameron p.1 valid))⟩

/-- No algorithmic test of good is needed. Each successful step carries
the original guarantee, even at inputs where tameness is unavailable. -/
theorem tryStep (two : ∀ a, 2 ≤ d a) (time : PBound e fun a => d a ^ lg (Fintype.card (Ω a))) :
    Finds O e (fun _ => 0) fun a =>
      Sum.elim (NextStep (R a) c (d a) (G a) (W a) (f a) (chain a))
        (fun _ : Unit => ¬good a) := by
  have hB : PTime e fun a => blocks (W a) (f a) := by polytime
  have respects (a) := (node a).respects _ List.mem_cons_self
  have inv (a) := (node a).invariant_blocks
  -- Step 2: look for a coarser invariant partition.
  obtain ⟨ℓ, hℓ, search⟩ := PTime.exists_blocks act.finset hG hB inv fun a =>
    Finset.forall_mem_image.2 fun p hp => Finset.forall_mem_image.2 fun q hq => by
      obtain ⟨g, hg, rfl⟩ := mem_orb.1 ((node a).eq_orb hp ▸ hq)
      exact ⟨g, hg, (respects a).smul_block (node a).invariant hg hp⟩
  refine .branch (fun a => ∃ β ∈ blocks (W a) (f a), ∃ β' ∈ blocks (W a) (f a), β ≠ β' ∧ ℓ a β = ℓ a β')
    (by polytime [PDec.bex]) ?_ ?_
  · refine ⟨fun p => .inl (.inl (G p.1, merge (W p.1) (f p.1) (fun β => ℓ p.1 β) :: f p.1 :: chain p.1)),
      PTime.computes (by polytime), fun ⟨a, joins⟩ => ?_⟩
    obtain ⟨β, hβ, β', hβ', ne⟩ := (search a).proper (((node a).proper _ _ rfl).trans card_blocks.ge)
    exact (node a).imprimitive (Nat.zero_lt_of_lt (two a)) (search a).invariant
      (Finset.one_lt_card.2 ⟨_, Finset.mem_image_of_mem _ hβ, _, Finset.mem_image_of_mem _ hβ', ne⟩) joins
  -- Step 3: test whether the group on the blocks is small.
  have group := PTime.induced act.finset hG hB inv
  have kernel := PTime.fixing_of_invariant act.finset hG hB inv
  have bound : PTime e fun a => d a ^ (c * Nat.log 2 (blocks (W a) (f a)).card) :=
    .powNat hd (by polytime) ((time.pow c).of_le fun a => by
      rw [← pow_mul']
      exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt (two a))
        (Nat.mul_le_mul_left c (Nat.le_succ_of_le (Nat.log_mono_right card_blocks_le))))
  refine .branch _ ((PDec.order_le group bound).pull _ ptree_sub) ?_ ?_
  · exact ⟨fun p => .inl (.inl (fixing (G p.1.1) (blocks (W p.1.1) (f p.1.1)), f p.1.1 :: chain p.1.1)),
      PTime.computes (by polytime), fun p => (node _).small p.2⟩
  -- Only good inputs need the promise that a naming exists.
  refine trySearch (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime) (fun p => node p.1.1) (fun p => tame p.1.1) (fun p => two p.1.1)
    ((time.pull _ ptree_sub).pull _ ptree_sub) fun ⟨⟨a, apart⟩, big⟩ valid => ?_
  have primitive := (search a).primitive fun β hβ β' hβ' eq => not_not.1 fun ne => apart ⟨β, hβ, β', hβ', ne, eq⟩
  have cameron := (tame a valid).primitive _ (induced (G a) (blocks (W a) (f a))) .refl
  rw [Nat.card_eq_finsetCard] at cameron
  obtain ⟨k, j, r, large, le, h⟩ := (cameron card_blocks_le primitive).resolve_left big
  exact ⟨k, j, r, le, h.nonempty_naming (inv a) large primitive⟩


#print axioms tryFrame
#print axioms trySearch
#print axioms tryStep

end GraphIsomorphism.Luks
end
