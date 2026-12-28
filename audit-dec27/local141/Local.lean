import TractableCSP.Algorithm

/-! Nontrivial coefficients imply local consistency. With no such test,
only nullary contradictions are detected. -/

namespace TractableCSP.Local141
open Finset Classical
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] {Γ : ConstraintLanguage D}
  {k : ℕ} {Z : Set (Partial V D)} {z : Partial V D} {R : Type} [CommRing R]

def Fits (y z : Partial V D) : Prop := ∀ i ∈ vars y, y i = z i

/-- Marginals on all smaller scopes are point masses, even with signed coefficients. -/
theorem marginal {μ : Partial V D → R} (h : SolvesSystem k Z z μ) (sz : #(vars z) ≤ k)
    (y : Partial V D) (sub : vars y ⊆ vars z) : μ y = if Fits y z then 1 else 0 := by
  by_cases eq : vars y = vars z
  · split
    · rename_i he
      have same : y = z := by
        funext i
        by_cases hi : i ∈ vars y
        · exact he i hi
        · have hn : i ∉ vars z := eq ▸ hi
          simp only [mem_vars, not_not] at hi hn
          rw [hi,hn]
      exact same ▸ h.fixes.1
    · rename_i he
      exact h.fixes.2 y eq (fun e => he (fun i _ => congrFun e i))
  have lt := card_lt_card (show vars y ⊂ vars z from ssubset_of_subset_of_ne sub eq)
  obtain ⟨v,hv,free⟩ := exists_of_ssubset (ssubset_of_subset_of_ne sub eq)
  have hy : y v = none := by simpa using free
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (mem_vars.mp hv)
  have inc (b : D) : vars (assign y v b) ⊆ vars z := by
    rw [vars_assign]
    exact insert_subset hv sub
  have step (b : D) := marginal h sz (assign y v b) (inc b)
  rw [← h.marginal y v (lt.trans_le sz) hy]
  rw [Fintype.sum_eq_single a]
  · rw [step,show Fits (assign y v a) z ↔ Fits y z from ?_]
    constructor
    · intro ht i hi
      have he : i ≠ v := by rintro rfl; contradiction
      simpa [assign,he] using ht i (by rw [vars_assign]; exact mem_insert_of_mem hi)
    · intro ht i hi
      rw [vars_assign,mem_insert] at hi
      by_cases he : i = v
      · subst i; simp [assign,ha]
      · simpa [assign,he] using ht i (hi.resolve_left he)
  · intro b hb
    rw [step,ite_eq_right]
    intro hf
    have hba := hf v (by rw [vars_assign]; simp)
    exact hb (by simpa [assign,ha] using hba)
termination_by #(vars z) - #(vars y)
decreasing_by rw [vars_assign,card_insert_of_notMem free]; omega

theorem local_of_test [Nontrivial R] (sz : #(vars z) ≤ k) (h : Extendable R k Z z) :
    Consistent k Z z := by
  obtain ⟨μ,hμ⟩ := h
  constructor
  · intro U
    have sub : vars (restrict z U) ⊆ vars z := by
      intro i hi
      by_cases e : i ∈ U
      · simpa [restrict,e] using hi
      · simp [restrict,e] at hi
    have hs : Fits (restrict z U) z := by
      intro i hi
      by_cases e : i ∈ U <;> simp [restrict,e] at hi ⊢
    by_contra hn
    have hz := hμ.support _ ((card_le_card sub).trans sz) hn
    rw [marginal hμ sz _ sub, ite_eq_left hs] at hz
    exact one_ne_zero hz
  · intro lt v e
    by_contra! hn
    have h1 := hμ.marginal z v lt e
    rw [sum_eq_zero (fun a _ => hμ.support _ (card_vars_assign lt v a) (hn a)), hμ.fixes.1] at h1
    exact zero_ne_one h1

def Local (k : ℕ) (I : Instance Γ V) :=
  SomethingSurvives (partialSolutions k I) (Consistent k)

abbrev Menu := ∀ (A : Type) [CommRing A], Prop

def Tested (S : Menu) (k : ℕ) (I : Instance Γ V) :=
  SomethingSurvives (partialSolutions k I) fun W u =>
    ∀ (A : Type) [CommRing A], S A → Extendable A k W u

theorem local_iff {I : Instance Γ V} : Local k I ↔
    ∃ W ⊆ partialSolutions k I, W.Nonempty ∧ ∀ y ∈ W, Consistent k W y :=
  somethingSurvives_iff fun sub ⟨down,up⟩ =>
    ⟨fun U => sub (down U),fun room v free => (up room v free).imp fun _ mem => sub mem⟩

theorem tested_iff {I : Instance Γ V} {S : Menu} : Tested S k I ↔
    ∃ W ⊆ partialSolutions k I, W.Nonempty ∧ ∀ y ∈ W,
      ∀ (A : Type) [CommRing A], S A → Extendable A k W y :=
  somethingSurvives_iff fun sub all A _ mem => (all A mem).mono sub

theorem tested_local [Nontrivial R] {I : Instance Γ V} {S : Menu} (mem : S R)
    (h : Tested S k I) : Local k I := by
  obtain ⟨W,sub,ne,all⟩ := tested_iff.mp h
  exact local_iff.mpr ⟨W,sub,ne,fun y hy => local_of_test (sub hy).1 (all y hy R mem)⟩

theorem solutions_tested {I : Instance Γ V} (h : HasSolution I) (S : Menu) : Tested S k I := by
  obtain ⟨W,sub,ne,all⟩ := cohomologicalAccepts_iff_exists_family.mp (h.cohomologicalAccepts k)
  exact tested_iff.mpr ⟨W,sub,ne,fun y hy _ _ _ => (all y hy).2.of_int⟩

theorem trivial_iff {I : Instance Γ V} {S : Menu}
    (small : ∀ (A : Type) [CommRing A], S A → Subsingleton A) :
    Tested S k I ↔ ∀ c ∈ I, Γ.arity c.1 = 0 → ∀ t, t ∈ Γ.rel c.1 := by
  constructor
  · intro h
    obtain ⟨W,sub,⟨z,hz⟩,_⟩ := tested_iff.mp h
    intro c hc he t
    exact (sub hz).2 c hc t (fun j => absurd j.isLt (by omega))
  · intro ok
    let y : Partial V D := fun _ => none
    have sy : y ∈ partialSolutions k I := by
      refine ⟨by simp [vars,y],fun c hc t ht => ok c hc ?_ t⟩
      by_contra! hn
      have hv := ht ⟨0,Nat.pos_of_ne_zero hn⟩
      contradiction
    refine tested_iff.mpr ⟨_,Set.Subset.rfl,⟨y,sy⟩,?_⟩
    intro u _ A _ mem
    let : Subsingleton A := small A mem
    exact ⟨fun _ => 0,fun _ _ _ _ => Subsingleton.elim _ _,fun _ _ _ => rfl,
      Subsingleton.elim _ _,fun _ _ _ => rfl⟩

#print axioms marginal
#print axioms local_of_test
#print axioms local_iff
#print axioms tested_iff
#print axioms tested_local
#print axioms solutions_tested
#print axioms trivial_iff
end TractableCSP.Local141
