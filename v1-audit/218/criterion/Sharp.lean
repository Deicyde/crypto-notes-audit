open Finset
namespace EssentialCovers

variable {K : Type} [Field K] [CharZero K] {n : ℕ} {C : Finset (Equation K n)}

theorem Bridge.weak_of_splitting : Bridge.Weak K n := by
  intro U hall
  obtain ⟨_,survives⟩ := exists_survives_of_two_each hall
  exact survives.not_isCover

theorem IsCover.exists_crowded (cover : IsCover C) : ∃ J ⊆ C, Crowded J :=
  Bridge.upgrade Bridge.weak_of_splitting Bridge.weak_of_splitting cover

end EssentialCovers
