import Lists
import Columns

noncomputable section
namespace Columns197
open TwoSource
variable {n N m k r : ℕ} {ε : ℝ} {I : Type} [Fintype I]

theorem card_bits (n : ℕ) : Fintype.card (BitString n) = 2^n := by
  unfold BitString
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem coin (j : Fin m) (b : ZMod 2) :
    (unif (BitString m)).pr (fun z => z j = b) = 1/2 := by
  have h : ((unif (BitString m)).map fun z => z j) = unif (ZMod 2) := by
    rw [unif_pi (fun _ : Fin m => ZMod 2)]
    exact Law.pi_map_apply (fun _ : Fin m => unif (ZMod 2)) j
  change ((unif (BitString m)).map fun z => z j).pr (· = b) = _
  rw [h,pr_unif_eq,ZMod.card,Nat.cast_ofNat]

theorem cannot_fix (S : Finset (BitString n)) (hs : S.Nonempty)
    (f : BitString n → BitString m) (j : Fin m) (b : ZMod 2)
    (same : ∀ x ∈ S, f x j = b) (small : ε < 1/2) :
    ¬ Close ε ((unifOn S hs).map f) (unif _) := by
  intro near
  have event := near.pr_le fun z => z j = b
  have one : (unifOn S hs).pr (fun x => f x j = b) = 1 := by
    rw [Law.pr_eq_one_iff,support_unifOn]
    exact same
  rw [coin,Law.pr_map,one] at event
  linarith

/-- Number of possible exceptional sets in the ordinary column conclusion.
It suffices that the guarantee cover each admissible law by one such set. -/
theorem alternatives (f : BitString n → BitString N → BitString m)
    (B : I → Finset (BitString N)) (enough : 0 < m) (small : ε < 1/2)
    (hk : k ≤ n) (hr : r ≤ N) (size : ∀ i, (B i).card ≤ 2^r)
    (works : ∀ X : Law (BitString n), X.HasMinEntropy k →
      ∃ i, ∀ y ∉ B i, Close ε (X.map fun x => f x y) (unif _)) :
    2^((N-r)*(n-k)) ≤ Fintype.card I := by
  let j : Fin m := ⟨0,enough⟩
  refine Lists197.many (fun x y => f x y j) B (card_bits n) (card_bits N)
    (ZMod.card 2) hk hr size ?_
  intro S card
  have hs : S.Nonempty := Finset.card_pos.mp (by rw [card]; positivity)
  obtain ⟨i,hi⟩ := works _ (flat_source hs card)
  exact ⟨i,fun y b same => by
    by_contra out
    exact cannot_fix S hs (fun x => f x y) j b same small (hi y out)⟩

#print axioms card_bits
#print axioms coin
#print axioms cannot_fix
#print axioms alternatives
end Columns197
end
