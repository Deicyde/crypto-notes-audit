import Source180

/-! Once the weighted characters have been matched, the row and column
characters identify independent permutations of the two indices. -/
namespace MappingClasses.Hardness.Audit180
open Finset Sum Edge180
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup X]

omit [Fintype ι] in
theorem even_sum {a : ι → ℤ} (h : ∀ i, parity (a i) = 1) (s : Finset ι) :
    parity (∑ i ∈ s, a i) = 1 := by
  induction s using Finset.induction with
  | empty => simp [parity]
  | insert i s hi ih => rw [sum_insert hi, parity_add, h, ih, mul_one]

theorem row_active {v : Features ι → Sign X} {x : X} {a : ι × ι → ℤ}
    (ha : realizes v x (measure a)) (i : ι) (h : (v (inl (inl i))).val x = -1) :
    ∃ j, (v (inr (i,j))).val x ≠ 1 := by
  by_contra! none
  have hz := even_sum (a := fun j => a (i,j))
    (fun j => (ha (inr (i,j))).trans (none j)) univ
  have neg : parity (onNeck rowOrColumn a (inl i)) = -1 := (ha (inl (inl i))).trans h
  rw [row, hz] at neg
  contradiction

theorem col_active {v : Features ι → Sign X} {x : X} {a : ι × ι → ℤ}
    (ha : realizes v x (measure a)) (j : ι) (h : (v (inl (inr j))).val x = -1) :
    ∃ i, (v (inr (i,j))).val x ≠ 1 := by
  by_contra! none
  have hz := even_sum (a := fun i => a (i,j))
    (fun i => (ha (inr (i,j))).trans (none i)) univ
  have neg : parity (onNeck rowOrColumn a (inr j)) = -1 := (ha (inl (inr j))).trans h
  rw [col] at neg
  unfold parity at neg hz
  split_ifs at *
  omega

theorem singleton {u : Features ι → Sign X}
    (full : ∀ a, ∃ x, realizes u x (measure a)) (i j : ι) :
    ∃ x, (u (inl (inl i))).val x = -1 ∧ (u (inl (inr j))).val x = -1 ∧
      ∀ e : ι × ι, (u (inr e)).val x ≠ 1 → e = (i,j) := by
  let a : ι × ι → ℤ := fun e => if e = (i,j) then 1 else 0
  obtain ⟨x,h⟩ := full a
  refine ⟨x,?_,?_,?_⟩
  · rw [← h]
    simp [measure, row, a, parity]
  · rw [← h]
    simp [measure, col, a, parity]
  · intro e ne
    by_contra bad
    exact ne (by rw [← h]; simp [measure, a, bad, parity])

omit [DecidableEq ι] in
theorem lanes {D D' : ι × ι → ℕ}
    (g : Equiv.Perm (Features ι)) (hg : ∀ f, weights D' (g f) = weights D f)
    (c : ι → Features ι) (inj : Function.Injective c)
    (kind : ∀ i f, weights D' f = weights D (c i) → ∃ j, f = c j) :
    ∃ σ : Equiv.Perm ι, ∀ i, g (c i) = c (σ i) := by
  choose s hs using fun i => kind i (g (c i)) (hg _)
  have hi : Function.Injective s := by
    intro i j eq
    apply inj
    apply g.injective
    rw [hs, hs, eq]
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp hi),hs⟩

theorem grid {D D' : ι × ι → ℕ} (large' : ∀ e, 6 ≤ D' e)
    (u v : Features ι → Sign X)
    (full : ∀ a, ∃ x, realizes u x (measure a))
    (rep : ∀ x, ∃ a, realizes v x (measure a))
    (matched : ∃ g : Equiv.Perm (Features ι), ∀ f,
      (v (g f)).val = (u f).val ∧ weights D' (g f) = weights D f) :
    ∃ σ τ : Equiv.Perm ι, ∀ i j, D' (σ i, τ j) = D (i,j) := by
  obtain ⟨g, hg⟩ := matched
  have hw := fun f => (hg f).2
  have val := fun f => (hg f).1
  obtain ⟨σ, hs⟩ := lanes g hw (fun i => inl (inl i))
    (fun _ _ h => inl.inj (inl.inj h)) (by
      rintro i ((j|j)|e) h
      · exact ⟨j,rfl⟩
      · norm_num [weights] at h
      · have := large' e; simp [weights] at h; omega)
  obtain ⟨τ, ht⟩ := lanes g hw (fun j => inl (inr j))
    (fun _ _ h => inr.inj (inl.inj h)) (by
      rintro i ((j|j)|e) h
      · norm_num [weights] at h
      · exact ⟨j,rfl⟩
      · have := large' e; simp [weights] at h; omega)
  refine ⟨σ,τ,fun i j => ?_⟩
  obtain ⟨x,ri,cj,only⟩ := singleton full i j
  obtain ⟨a,ha⟩ := rep x
  have force (e : ι × ι) (ne : (v (inr e)).val x ≠ 1) : g (inr (i,j)) = inr e := by
    obtain ⟨f,eq⟩ := g.surjective (inr e)
    have c := hw f
    rw [eq] at c
    rcases f with (k|k)|b
    · have := large' e; simp [weights] at c; omega
    · have := large' e; simp [weights] at c; omega
    · rw [← eq, val] at ne
      rw [← only b ne]
      exact eq
  obtain ⟨l,hl⟩ := row_active ha (σ i) (by rw [← hs, val]; exact ri)
  obtain ⟨k,hk⟩ := col_active ha (τ j) (by rw [← ht, val]; exact cj)
  have eq := force (σ i,l) hl
  have both := inr.inj (eq.symm.trans (force (k,τ j) hk))
  have w := hw (inr (i,j))
  rw [eq, show l = τ j from congrArg Prod.snd both] at w
  exact Int.ofNat_inj.mp w

#print axioms even_sum
#print axioms row_active
#print axioms col_active
#print axioms singleton
#print axioms lanes
#print axioms grid
end MappingClasses.Hardness.Audit180
