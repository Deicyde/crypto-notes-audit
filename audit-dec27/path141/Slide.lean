noncomputable section
namespace TractableCSP.PathTest
open Finset Classical

variable {V D R : Type} [Fintype V] [DecidableEq V] [Fintype D] [CommRing R]
  {k : ℕ} {Z : Set (Partial V D)} {start : Partial V D} {μ : Partial V D → R}
  {v : V} {a : D} {z : Partial V D}

def FixedAt (μ : Partial V D → R) (z : Partial V D) : Prop :=
  μ z = 1 ∧ ∀ y, vars y = vars z → y ≠ z → μ y = 0

omit [Fintype D] in
/-- Recover the old assignment and the new coordinate from any row of the larger scope. -/
theorem decompose {w : Partial V D} (fresh : z v = none) (same : vars w = insert v (vars z)) :
    ∃ y b, vars y = vars z ∧ assign y v b = w := by
  have some : w v ≠ none := mem_vars.mp (by rw [same];exact mem_insert_self ..)
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp some
  refine ⟨Function.update w v none,b,?_,?_⟩
  · ext i
    by_cases hi : i = v
    · simp [hi,fresh]
    · simp only [mem_vars,Function.update_of_ne hi]
      rw [← mem_vars, same,mem_insert,or_iff_right hi,mem_vars]
  · funext i
    by_cases hi : i = v <;> simp [assign,hi,hb]

theorem contained [Nontrivial R] (h : SolvesSystem k Z start μ) (small : (vars z).card ≤ k)
    (fix : FixedAt μ z) : z ∈ Z := by
  by_contra outside
  exact one_ne_zero (fix.1.symm.trans (h.support z small outside))

/-- Marginalizing a point mass forgets one coordinate, also for signed weights. -/
theorem forget (h : SolvesSystem k Z start μ) (small : (vars z).card < k)
    (fresh : z v = none) (fix : FixedAt μ (assign z v a)) : FixedAt μ z := by
  constructor
  · rw [← h.marginal z v small fresh, sum_eq_single a, fix.1]
    · intro b _ ne
      exact fix.2 _ (by rw [vars_assign,vars_assign]) (fun e =>
        ne (by simpa [assign] using congrFun e v))
    · simp
  · intro y same ne
    have free : y v = none := by
      by_contra no
      exact (mem_vars.mp (same ▸ mem_vars.mpr no)) fresh
    rw [← h.marginal y v (same ▸ small) free]
    exact sum_eq_zero fun b _ => fix.2 _ (by rw [vars_assign,vars_assign,same]) fun e =>
      ne (funext fun i => by
        by_cases hi : i = v
        · rw [hi,free,fresh]
        · simpa [assign,hi] using congrFun e i)

/-- Every old assignment has at most one legal next value. This rules out
hidden cancellations in old rows of mass zero. -/
theorem force (h : SolvesSystem k Z start μ) (small : (vars z).card < k)
    (fresh : z v = none) (fix : FixedAt μ z)
    (unique : ∀ y, vars y = vars z → ∀ b c, assign y v b ∈ Z → assign y v c ∈ Z → b = c)
    (next : ∀ b, assign z v b ∈ Z → b = a) :
    FixedAt μ (assign z v a) := by
  constructor
  · have sum := h.marginal z v small fresh
    rw [sum_eq_single a,fix.1] at sum
    · exact sum
    · intro b _ ne
      exact h.support _ (card_vars_assign small v b) (fun mem => ne (next b mem))
    · simp
  · intro w scope ne
    rw [vars_assign] at scope
    obtain ⟨y,b,same,rfl⟩ := decompose fresh scope
    have room : (vars y).card < k := by rwa [same]
    by_cases ok : assign y v b ∈ Z
    · have different : y ≠ z := by
        rintro rfl
        exact ne (by rw [next b ok])
      have free : y v = none := by
        by_contra no
        exact (mem_vars.mp (same ▸ mem_vars.mpr no)) fresh
      have sum := h.marginal y v room free
      rw [sum_eq_single b,fix.2 y same different] at sum
      · exact sum
      · intro c _ other
        exact h.support _ (card_vars_assign room v c) (fun mem => other (unique y same c b mem ok))
      · simp
    · exact h.support _ (card_vars_assign room v b) ok

#print axioms decompose
#print axioms contained
#print axioms forget
#print axioms force
end TractableCSP.PathTest
end
