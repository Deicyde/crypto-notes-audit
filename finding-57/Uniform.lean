import Std

/- Equal-weight version of the counting argument in Note 177, Lemma 4.1.
   Rows are distinct. A pin fixes some positions. "capacity" is the
   elementary fact that fixing i positions leaves at most total/(2r)^i
   completions. The proof never assumes a weighted law is uniform. -/
namespace UniformRows

private theorem maximizer {P : Type} (f : P → Nat) (start : P) (bound : Nat)
    (h : ∀ p, f p ≤ bound) : ∃ p, ∀ q, f q ≤ f p := by
  induction bound with
  | zero =>
    exact ⟨start, fun q => Nat.le_trans (h q) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases hit : ∃ p, f p = b + 1
    · obtain ⟨p, hp⟩ := hit
      exact ⟨p, fun q => hp.symm ▸ h q⟩
    · apply ih
      intro p
      have := h p
      have ne : f p ≠ b + 1 := fun he => hit ⟨p, he⟩
      omega

private theorem minimum {R : Type} (score : R → Nat) (xs : List R) (pos : 0 < xs.length) :
    ∃ x ∈ xs, ∀ y ∈ xs, score x ≤ score y := by
  induction xs with
  | nil => simp at pos
  | cons a xs ih =>
    by_cases h : 0 < xs.length
    · obtain ⟨x, hx, least⟩ := ih h
      by_cases small : score a ≤ score x
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with eq | mem
        · exact eq ▸ Nat.le_refl _
        · exact Nat.le_trans small (least y mem)
      · refine ⟨x, by simp [hx], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with eq | mem
        · subst y; omega
        · exact least y mem
    · have hx : xs = [] := by simpa using h
      subst xs
      exact ⟨a, by simp, by simp⟩

/-- Uniform probability bound, with denominators cleared. Testing all
pins q of the larger width includes every extension of p by j positions. -/
def Flat {R P : Type} (width : P → Nat) (fits : P → R → Bool)
    (r : Nat) (p : P) (ys : List R) : Prop :=
  ∀ (q : P) (j : Nat), width q = width p + j →
    r ^ j * (ys.filter (fits q)).length ≤ ys.length

/-- Any exceptional list larger than the budget contains a row with
an equal-weight witness from that same list, using fewer than w pins. -/
theorem uniform_witness {R P : Type} (width : P → Nat) (fits : P → R → Bool)
    (empty : P) (emptyWidth : width empty = 0) (emptyFits : ∀ x, fits empty x = true)
    (score : R → Nat) (r w total : Nat) (hr : 0 < r) (zs : List R) (distinct : zs.Nodup)
    (capacity : ∀ p, (2*r) ^ width p * (zs.filter (fits p)).length ≤ total)
    (large : total < 2 ^ w * zs.length) :
    ∃ x ∈ zs, ∃ p, width p < w ∧ fits p x = true ∧
      ∃ ys : List R, ys.Nodup ∧ x ∈ ys ∧
        (∀ y ∈ ys, y ∈ zs ∧ fits p y = true ∧ score x ≤ score y) ∧ Flat width fits r p ys := by
  let mass (p : P) := r ^ width p * (zs.filter (fits p)).length
  have cap (p : P) : 2 ^ width p * mass p ≤ total := by
    simpa only [mass, Nat.mul_pow, Nat.mul_assoc] using capacity p
  obtain ⟨p, best⟩ := maximizer mass empty total fun p =>
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))) (cap p)
  have lower : zs.length ≤ mass p := by
    have all := List.filter_eq_self.mpr (fun x (_ : x ∈ zs) => emptyFits x)
    have h := best empty
    change r ^ width empty * (zs.filter (fits empty)).length ≤ mass p at h
    simpa only [all, emptyWidth, Nat.pow_zero, Nat.one_mul] using h
  have small : width p < w := by
    apply Nat.lt_of_not_ge
    intro hw
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 2) hw) lower) (cap p)) large
  let ys := zs.filter (fits p)
  have pos : 0 < ys.length := by
    apply Nat.pos_of_ne_zero
    intro hz
    change (zs.filter (fits p)).length = 0 at hz
    have zl : zs.length = 0 := by simpa [mass, hz] using lower
    simp [zl] at large
  obtain ⟨x,hx,least⟩ := minimum score ys pos
  have mem := List.mem_filter.mp hx
  refine ⟨x, mem.1, p, small, mem.2, ys, (List.filter_sublist).nodup distinct, hx, ?_, ?_⟩
  · intro y hy
    have hm := List.mem_filter.mp hy
    exact ⟨hm.1, hm.2, least y hy⟩
  · intro q j hq
    have le : (ys.filter (fits q)).length ≤ (zs.filter (fits q)).length := by
      have eq : ys.filter (fits q) = (zs.filter (fits q)).filter (fits p) := by
        simp only [ys, List.filter_filter, Bool.and_comm]
      rw [eq]
      exact List.length_filter_le _ _
    apply Nat.le_trans (Nat.mul_le_mul_left _ le)
    have h := best q
    unfold mass at h
    rw [hq, Nat.pow_add, Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos hr)

#print axioms uniform_witness
end UniformRows
