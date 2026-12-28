import Selectors
/- The finite length argument, conditional on the prefix and suffix summaries.
   The two-way machine and lane constructions are given in Length.md. -/
namespace FixedLength
variable {α : Type} {B A : Nat}

theorem repeatWithin (f : Nat → Fin B) :
    ∃ i j : Nat, i < j ∧ j ≤ B ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  let g : Fin (B+1) → Fin B := fun i => f i.val
  have inj : Function.Injective g := by
    intro i j eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with a|a|a
    · exact False.elim (h ⟨_, _, a, by omega, eq⟩)
    · exact a
    · exact False.elim (h ⟨_, _, a, by omega, eq.symm⟩)
  have := SelectorAudit.size_le g inj
  omega

theorem periodic (f : Nat → Fin A) (step : ∀ i j, f i = f j → f (i+1) = f (j+1)) :
    ∃ p, 0 < p ∧ p ≤ A ∧ ∀ k t, A ≤ k → f (k + t*p) = f k := by
  obtain ⟨i, j, h, hj, eq⟩ := repeatWithin f
  have all (n : Nat) : f (i+n) = f (j+n) := by
    induction n with
    | zero => exact eq
    | succ n ih => exact step _ _ ih
  have move (m : Nat) (hm : A ≤ m) : f (m+(j-i)) = f m := by
    have u := (all (m-i)).symm
    rw [show i+(m-i)=m by omega, show j+(m-i)=m+(j-i) by omega] at u
    exact u
  refine ⟨j-i, by omega, by omega, ?_⟩
  intro k t hk
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, move _ (by omega), ih]

theorem short (pref : List α → Fin B)
    (append : ∀ x y, pref x = pref y → ∀ z, pref (x ++ z) = pref (y ++ z))
    (w : List α) : ∃ v, v.length < B ∧ pref v = pref w := by
  suffices aux : ∀ m, ∀ u : List α, u.length ≤ m → ∃ v, v.length < B ∧ pref v = pref u from
    aux w.length w (Nat.le_refl _)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u hu
    by_cases h : u.length < B
    · exact ⟨u, h, rfl⟩
    obtain ⟨i, j, hij, hj, eq⟩ := repeatWithin (fun i => pref (u.take i))
    let v := u.take i ++ u.drop j
    have shorter : v.length < m := by simp [v]; omega
    have e : pref v = pref u := by
      have r := append _ _ eq (u.drop j)
      rw [List.take_append_drop] at r
      exact r
    obtain ⟨z, hz, ez⟩ := ih _ shorter v (Nat.le_refl _)
    exact ⟨z, hz, ez.trans e⟩

theorem transfer (pref : List α → Fin B)
    (append : ∀ x y, pref x = pref y → ∀ z, pref (x ++ z) = pref (y ++ z))
    (tail : Nat → Fin A) (agrees : Fin B → Fin A → Prop)
    {p N L : Nat} (period : ∀ k t, A ≤ k → tail (k + t*p) = tail k)
    (budget : A + L * B ≤ N) (cost : List α → Nat)
    (bound : ∀ w, cost w ≤ L * w.length) (aligned : ∀ w, p ∣ cost w)
    (exactN : ∀ w, cost w ≤ N → agrees (pref w) (tail (N - cost w))) :
    ∀ w, agrees (pref w) (tail N) := by
  intro w
  obtain ⟨v, hv, eq⟩ := short pref append w
  have le := Nat.le_trans (bound v) (Nat.mul_le_mul_left L (Nat.le_of_lt hv))
  obtain ⟨t, ht⟩ := aligned v
  have same := period (N - cost v) t (by omega)
  rw [Nat.mul_comm t, ← ht, Nat.sub_add_cancel (by omega)] at same
  rw [← eq, same]
  exact exactN _ (by omega)

#print axioms periodic
#print axioms short
#print axioms transfer
end FixedLength
