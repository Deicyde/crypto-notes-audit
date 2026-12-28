import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators

/-! Quantifier order for the ordinary fixed-column claim.
A list of possible exceptional sets must cover every short tuple of columns. -/

namespace Lists197

variable {X Y D I : Type} [Fintype X] [Fintype Y] [Fintype D] [Nonempty D] [Fintype I]
  {n k t r N : ℕ} (f : X → Y → D) (B : I → Finset Y)

omit [Fintype Y] in
/-- One source makes the named bit constant in each of the t columns.
The t constants need not be the same. -/
theorem prescribe (rows : Fintype.card X = 2^n) (alphabet : Fintype.card D = 2)
    (room : t+k ≤ n) (v : Fin t → Y) :
    ∃ S : Finset X, S.card = 2^k ∧ ∀ j, ∃ b, ∀ x ∈ S, f x (v j) = b := by
  classical
  let g : X → (Fin t → D) := fun x j => f x (v j)
  have big : Fintype.card (Fin t → D) * 2^k ≤ Fintype.card X := by
    rw [Fintype.card_fun, Fintype.card_fin, alphabet, ← Nat.pow_add, rows]
    exact Nat.pow_le_pow_right (by decide) room
  obtain ⟨b, hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card g big
  obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq hb
  exact ⟨S,card,fun j => ⟨b j,fun x hx =>
    congrFun (Finset.mem_filter.mp (sub hx)).2 j⟩⟩

/-- This is necessary when the allowed statistical distance is less than half.
Only uniform laws on exactly 2^k rows are used here. -/
def Covers (k : ℕ) : Prop :=
  ∀ S : Finset X, S.card = 2^k →
    ∃ i, ∀ y b, (∀ x ∈ S, f x y = b) → y ∈ B i

omit [Fintype I] [Fintype Y] in
theorem every_tuple (rows : Fintype.card X = 2^n) (alphabet : Fintype.card D = 2)
    (room : t+k ≤ n) (cover : Covers f B k) (v : Fin t → Y) :
    ∃ i, ∀ j, v j ∈ B i := by
  obtain ⟨S, card, equal⟩ := prescribe f rows alphabet room v
  obtain ⟨i,hi⟩ := cover S card
  refine ⟨i,fun j => ?_⟩
  obtain ⟨b,h⟩ := equal j
  exact hi _ b h

theorem count (small : ∀ i, (B i).card ≤ 2^r)
    (tuples : ∀ v : Fin t → Y, ∃ i, ∀ j, v j ∈ B i) :
    Fintype.card Y ^ t ≤ Fintype.card I * (2^r)^t := by
  classical
  let forget : (Σ i : I, Fin t → ↥(B i)) → (Fin t → Y) := fun z j => (z.2 j).val
  have onto : Function.Surjective forget := by
    intro v
    obtain ⟨i,h⟩ := tuples v
    exact ⟨⟨i,fun j => ⟨v j,h j⟩⟩,rfl⟩
  have room := Fintype.card_le_of_surjective forget onto
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_sigma] at room
  refine room.trans ?_
  have bound := Finset.sum_le_card_nsmul (Finset.univ : Finset I)
    (fun i => Fintype.card (Fin t → ↥(B i))) ((2^r)^t) (fun i _ => by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      exact Nat.pow_le_pow_left (small i) _)
  simpa only [smul_eq_mul,Finset.card_univ] using bound

theorem many (rows : Fintype.card X = 2^n) (cols : Fintype.card Y = 2^N)
    (alphabet : Fintype.card D = 2) (hk : k ≤ n) (hr : r ≤ N)
    (small : ∀ i, (B i).card ≤ 2^r) (cover : Covers f B k) :
    2^((N-r)*(n-k)) ≤ Fintype.card I := by
  have bound := count B small (every_tuple f B rows alphabet (Nat.sub_add_cancel hk).le cover)
  rw [cols, ← Nat.pow_mul, ← Nat.pow_mul] at bound
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := r*(n-k)))
  rw [← Nat.pow_add, ← Nat.add_mul, Nat.sub_add_cancel hr]
  exact bound

#print axioms prescribe
#print axioms every_tuple
#print axioms count
#print axioms many
end Lists197
