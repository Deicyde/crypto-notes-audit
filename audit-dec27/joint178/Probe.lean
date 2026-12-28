import Choice178

/-! A total frame search, adapting Luks/Recognition.lean (Lemma 11.5,
CC0). The orbit budget needs only invariance. A naming is used in the
proof that some triple passes, never as a premise of the computation. -/
noncomputable section
namespace GraphIsomorphism
open Complexity Equiv PermGroups Pointwise

variable {α : Type} {e : α → Tree}

/-- On a nonempty listed type choose a passing candidate if there is
one. The output may be any candidate when they all fail the test. -/
theorem probe_choice {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]
    {ok : ∀ a, ι a → Prop} (items : Listed e ι)
    (test : PDec (ext e ι) fun p => ok p.1 p.2) (ne : ∀ a, Nonempty (ι a)) :
    ∃ t : ∀ a, ι a, PTime e t ∧ ∀ a, (∃ u, ok a u) → ok a (t a) := by
  have available : PDec e fun a => ∃ u, ok a u := PDec.ex (p := ok) items test
  refine PDec.exists_ptime (p := fun a t => (∃ u, ok a u) → ok a t) items
    (PDec.imp available.weaken test) ?_
  intro a
  by_cases pass : ∃ u, ok a u
  · obtain ⟨u, hu⟩ := pass
    exact ⟨u, fun _ => hu⟩
  · obtain ⟨u⟩ := ne a
    exact ⟨u, fun h => (pass h).elim⟩

variable {V Y : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Coded (Y a)] [∀ a, DecidableEq (Y a)] [∀ a, MulAction (Perm (V a)) (Y a)]
  {G : ∀ a, Subgroup (Perm (V a))} {B : ∀ a, Finset (Y a)} {d : α → ℕ}

/-- A client must still check IsFrame before using the result. This
check is polynomial by pdec_isFrame, even without a naming. -/
theorem probe_frame [∀ a, Fintype (Y a)] (act : PAct e V Y) (hd : PTime e d)
    (hG : PTime e G) (hB : PTime e B) (two : ∀ a, 2 ≤ (B a).card)
    (inv : ∀ a, Invariant (G a) (B a)) :
    ∃ F : ∀ a, Finset (Finset (Finset (Y a))), PTime e F ∧ ∀ a,
      (∃ k j r, k ≤ d a ∧ Nonempty (Naming (G a) (B a) k j r)) →
        IsFrame (d a) (G a) (B a) (F a) := by
  have triples : PTime e fun a => B a ×ˢ B a ×ˢ B a := hB.sprod (hB.sprod hB)
  let guess (a) (t : {t // t ∈ B a ×ˢ B a ×ˢ B a}) :=
    Forks.frame (B a) (orb (G a) t.1) ((B a).card * d a + 1)
  have orbit : PTime (ext e fun a => {t // t ∈ B a ×ˢ B a ×ˢ B a}) fun p => orb (G p.1) p.2.1 :=
    .orb_of_bound (by polytime) hG.weaken PTime.var.subtypeVal (triples.card.weaken.pbound.of_le fun ⟨a, t, ht⟩ => by
      refine Finset.card_le_card (Invariant.orb_subset (fun g hg t => ?_) ht)
      simp [(inv a).smul_mem_iff hg])
  have computed : PTime (ext e fun a => {t // t ∈ B a ×ˢ B a ×ˢ B a}) fun p => guess p.1 p.2 :=
    Forks.ptime_frame hB.weaken orbit (hB.card.mulNat hd).succ.weaken
  obtain ⟨t, ht, spec⟩ := probe_choice
    (ok := fun a t => IsFrame (d a) (G a) (B a) (guess a t)) (.coeFinset triples)
    (pdec_isFrame (act.pull _ ptree_ext) hd.weaken hG.weaken hB.weaken computed) fun a => by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (two a))
      exact ⟨⟨(x,x,x), by simp [hx]⟩⟩
  refine ⟨fun a => guess a (t a), PTime.subst (f := guess) computed ht, ?_⟩
  rintro a ⟨k, j, r, le, ⟨N⟩⟩
  apply spec a
  have bounds := N.bounds
  obtain ⟨b, ω, ν, h⟩ := N.exists_arc_removing ⟨0, by omega⟩ ⟨0, by omega⟩
  obtain ⟨c, ν', ne, h'⟩ := h.exists_other
  have fork : N.IsFork (ω, ν, ν') := ⟨_, _, b, c, ne, h, h'⟩
  have few : r ≤ (B a).card :=
    N.size ▸ Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (N.two_le_choose (two a)) r)
  refine ⟨⟨(ω, ν, ν'), by simp [h.1, h.2.1, h'.2.1]⟩, ?_⟩
  dsimp only [guess]
  rw [Forks.frame_eq (fun t => mem_orb.trans (fork.orbit t)) (Nat.lt_succ_of_le (Nat.mul_le_mul few le))]
  exact N.isFrame le (two a)

#print axioms probe_choice
#print axioms probe_frame
end GraphIsomorphism
end
