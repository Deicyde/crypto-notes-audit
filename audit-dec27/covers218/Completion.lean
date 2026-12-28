import Std
namespace Completion

/-- Each defining equation of a signed coordinate cube has residual −1, 0
    or 1 in bit coordinates. The head takes the least significant place. -/
def combine : List Int → Int
  | [] => 0
  | r::rs => r + 2 * combine rs

theorem exact (rs : List Int) (bound : ∀ r ∈ rs, -1 ≤ r ∧ r ≤ 1) :
    combine rs = 0 ↔ ∀ r ∈ rs, r = 0 := by
  induction rs with
  | nil => simp [combine]
  | cons r rs ih =>
    have one := bound r List.mem_cons_self
    have rest := ih (fun t ht => bound t (List.mem_cons_of_mem _ ht))
    rw [combine,List.forall_mem_cons,← rest]
    omega

/-- A row that is solely responsible for a bit loses its private witness
    after that bit is flipped. The other rows still miss the flipped point. -/
theorem no_single_owner {R V : Type} (hit : R → V → Prop)
    (flip : V → V) (cover : ∀ x, ∃ i, hit i x)
    (j : R) (x : V) (privateAt : ∀ i, hit i x ↔ i = j) (lost : ¬ hit j (flip x)) :
    ∃ i, i ≠ j ∧ ¬ hit i x ∧ hit i (flip x) := by
  obtain ⟨i,h⟩ := cover (flip x)
  have ne : i ≠ j := by intro e; subst i; exact lost h
  exact ⟨i,ne,fun a => ne ((privateAt i).mp a),h⟩

#print axioms exact
#print axioms no_single_owner
end Completion
