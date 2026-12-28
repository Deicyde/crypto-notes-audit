
namespace Faces
open Function
open scoped Classical
variable {K : Type*} [Field K] {n : ℕ} {C : Finset (Equation K n)}

/-- Every Boolean face free in exactly I has a common owner, which can depend
on the fixed coordinates. This uses only the incidence table. -/
def Free (C : Finset (Equation K n)) (I : Finset (Fin n)) : Prop :=
  ∀ x ∈ cube K n, ∃ e ∈ C, ∀ y ∈ cube K n, (∀ i ∉ I, y i = x i) → e.Holds y

def Forced (C : Finset (Equation K n)) (i : Fin n) : Prop := ¬ Free C {i}

theorem update_vertex {x : Fin n → K} (hx : x ∈ cube K n) (i : Fin n) {z : K}
    (hz : z = 0 ∨ z = 1) : update x i z ∈ cube K n := by
  intro j
  by_cases h : j = i
  · subst j
    rwa [update_self]
  · rw [update_of_ne h]
    exact hx j

theorem separate (e : Equation K n) (x : Fin n → K) (i : Fin n) (z : K) :
    ∑ j, e.coeff j * update x i z j =
      e.coeff i * z + ∑ j ∈ univ.erase i, e.coeff j * x j := by
  rw [← add_sum_erase _ _ (mem_univ i), update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem zero_of_endpoints (e : Equation K n) (x : Fin n → K) (i : Fin n)
    (a : e.Holds (update x i 0)) (b : e.Holds (update x i 1)) : e.coeff i = 0 := by
  unfold Equation.Holds at a b
  have h := a.trans b.symm
  rw [separate, separate, mul_zero, mul_one] at h
  exact (add_right_cancel h).symm

theorem free_iff (I : Finset (Fin n)) :
    Free C I ↔ ∃ D ⊆ C, IsCover D ∧ ∀ e ∈ D, ∀ i ∈ I, e.coeff i = 0 := by
  constructor
  · intro free
    let D := C.filter fun e => ∀ i ∈ I, e.coeff i = 0
    refine ⟨D, filter_subset _ _, ?_, fun _ h => (mem_filter.mp h).2⟩
    intro x hx
    obtain ⟨e, he, face⟩ := free x hx
    refine ⟨e, mem_filter.mpr ⟨he, ?_⟩, face x hx (fun _ _ => rfl)⟩
    intro i hi
    have owner (z : K) (hz : z = 0 ∨ z = 1) : e.Holds (update x i z) := by
      refine face _ (update_vertex hx i hz) fun j hj => update_of_ne ?_ _ _
      exact fun eq => hj (eq.symm ▸ hi)
    exact zero_of_endpoints e x i (owner 0 (.inl rfl)) (owner 1 (.inr rfl))
  · rintro ⟨D, sub, cover, zero⟩ x hx
    obtain ⟨e, he, yes⟩ := cover x hx
    refine ⟨e, sub he, fun y _ agree => ?_⟩
    unfold Equation.Holds at yes ⊢
    rw [← yes]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ I
    · rw [zero e he i hi, zero_mul, zero_mul]
    · rw [agree i hi]

theorem forced_iff (i : Fin n) :
    Forced C i ↔ ∀ D ⊆ C, IsCover D → ∃ e ∈ D, e.coeff i ≠ 0 := by
  constructor
  · intro h D hd cov
    by_contra miss
    apply h
    refine (free_iff _).mpr ⟨D, hd, cov, ?_⟩
    intro e he j hj
    rw [mem_singleton.mp hj]
    exact by_contra fun ne => miss ⟨e, he, ne⟩
  · intro h free
    obtain ⟨D, hd, cov, zero⟩ := (free_iff _).mp free
    obtain ⟨e, he, ne⟩ := h D hd cov
    exact ne (zero e he i (mem_singleton_self _))

theorem edge_iff (i : Fin n) :
    Forced C i ↔ ∃ x ∈ cube K n, ∀ e ∈ C,
      ¬ (e.Holds (update x i 0) ∧ e.Holds (update x i 1)) := by
  constructor
  · intro forced
    by_contra no
    apply forced
    intro x hx
    have owner : ∃ e ∈ C, e.Holds (update x i 0) ∧ e.Holds (update x i 1) := by
      by_contra miss
      exact no ⟨x, hx, fun e he both => miss ⟨e, he, both⟩⟩
    obtain ⟨e, he, a, b⟩ := owner
    refine ⟨e, he, fun y hy agree => ?_⟩
    have eq : y = update x i (y i) := by
      funext j
      by_cases ij : j = i
      · subst j
        rw [update_self]
      · rw [update_of_ne ij]
        exact agree j (fun hj => ij (mem_singleton.mp hj))
    rcases hy i with h | h
    · rw [h] at eq
      rwa [eq]
    · rw [h] at eq
      rwa [eq]
  · rintro ⟨x, hx, miss⟩ free
    obtain ⟨e, he, face⟩ := free x hx
    have owner (z : K) (hz : z = 0 ∨ z = 1) : e.Holds (update x i z) :=
      face _ (update_vertex hx i hz) fun j hj => update_of_ne (fun h => hj (mem_singleton.mpr h)) _ _
    exact miss e he ⟨owner 0 (.inl rfl), owner 1 (.inr rfl)⟩

theorem thin (h : IsCover C) :
    ∃ D ⊆ C, IsCover D ∧ ∀ E ⊂ D, ¬ IsCover E := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases red : ∃ D ⊂ C, IsCover D
    · obtain ⟨D, hd, cov⟩ := red
      obtain ⟨E, he, ce, irr⟩ := ih D hd cov
      exact ⟨E, he.trans hd.1, ce, irr⟩
    · exact ⟨C, Subset.rfl, h, fun E he ce => red ⟨E, he, ce⟩⟩

theorem essential_forces (h : IsEssentialCover C) (i : Fin n) : Forced C i := by
  apply (forced_iff i).mpr
  intro D sub cover
  by_cases back : C ⊆ D
  · obtain ⟨e, he, uses⟩ := h.every_variable i
    exact ⟨e, back he, uses⟩
  · exact False.elim (h.irredundant D ⟨sub, back⟩ cover)

def IncidenceTest (C : Finset (Equation K n)) : Prop :=
  IsCover C ∧ ∀ i, Forced C i

theorem essential_subfamily (hn : 1 ≤ n) (h : IncidenceTest C) :
    ∃ D ⊆ C, IsEssentialCover D := by
  obtain ⟨D, sub, cov, irr⟩ := thin h.1
  refine ⟨D, sub, ?_, cov, irr, fun i => (forced_iff i).mp (h.2 i) D sub cov⟩
  intro e he
  by_contra bad
  have zero (i : Fin n) : e.coeff i = 0 := by_contra fun ne => bad ⟨i, ne⟩
  apply irr _ (erase_ssubset he)
  intro x hx
  obtain ⟨f, hf, yes⟩ := cov x hx
  refine ⟨f, mem_erase.mpr ⟨?_, hf⟩, yes⟩
  rintro rfl
  apply h.2 ⟨0, hn⟩
  intro y _
  refine ⟨f, sub he, fun z _ _ => ?_⟩
  unfold Equation.Holds at yes ⊢
  rw [← yes]
  exact sum_congr rfl fun i _ => by rw [zero i, zero_mul, zero_mul]

theorem dimension_zero (K : Type*) [Field K] :
    (∃ C : Finset (Equation K 0), #C = 1 ∧ IncidenceTest C) ∧
    ¬ ∃ D : Finset (Equation K 0), IsEssentialCover D := by
  let e : Equation K 0 := ⟨fun _ => 0, 0⟩
  refine ⟨⟨{e}, card_singleton _, ?_, fun i => Fin.elim0 i⟩, ?_⟩
  · intro y _
    exact ⟨e, mem_singleton_self _, by simp [e, Equation.Holds]⟩
  · rintro ⟨D, h⟩
    obtain ⟨f, hf, -⟩ := h.isCover 0 (fun _ => .inl rfl)
    obtain ⟨i, -⟩ := h.hyperplanes f hf
    exact Fin.elim0 i

theorem same_least (K : Type*) [Field K] (n t : ℕ) (hn : 1 ≤ n) :
    IsLeast {m | ∃ C : Finset (Equation K n), IsEssentialCover C ∧ #C = m} t ↔
    IsLeast {m | ∃ C : Finset (Equation K n), IncidenceTest C ∧ #C = m} t := by
  constructor
  · rintro ⟨⟨C, hc, card⟩, le⟩
    refine ⟨⟨C, ⟨hc.isCover, essential_forces hc⟩, card⟩, ?_⟩
    rintro _ ⟨D, hd, rfl⟩
    obtain ⟨E, sub, he⟩ := essential_subfamily hn hd
    exact (le ⟨E, he, rfl⟩).trans (card_le_card sub)
  · rintro ⟨⟨C, hc, card⟩, le⟩
    obtain ⟨D, sub, hd⟩ := essential_subfamily hn hc
    have small : t ≤ #D := le ⟨D, ⟨hd.isCover, essential_forces hd⟩, rfl⟩
    refine ⟨⟨D, hd, le_antisymm ((card_le_card sub).trans_eq card) small⟩, ?_⟩
    rintro _ ⟨E, he, rfl⟩
    exact le ⟨E, ⟨he.isCover, essential_forces he⟩, rfl⟩

theorem threshold {t : ℕ} (hn : 1 ≤ n)
    (lower : ∀ D : Finset (Equation K n), IsEssentialCover D → t ≤ #D)
    (size : #C ≤ t) : IsEssentialCover C ↔ IncidenceTest C := by
  constructor
  · intro h
    exact ⟨h.isCover, essential_forces h⟩
  · intro h
    obtain ⟨D, sub, hd⟩ := essential_subfamily hn h
    rwa [← eq_of_subset_of_card_le sub (size.trans (lower D hd))]

/-- Input is the exact upstream crowdedness conclusion for irredundant covers. -/
theorem one_short
    (lower : ∀ D : Finset (Equation K n), IsCover D → (∀ E ⊂ D, ¬ IsCover E) → Crowded D)
    (cov : IsCover C) (used : ∀ i, ∃ e ∈ C, e.coeff i ≠ 0)
    (size : #C ≤ (n + 1) / 2) :
    ∃ I : Finset (Fin n), n + 4 ≤ 2 * #C + #I ∧ Free C I := by
  obtain ⟨D, sub, hd, irr⟩ := thin cov
  have bound := lower D hd irr
  unfold Crowded at bound
  have small : #D < #C := by
    by_contra h
    have eq := eq_of_subset_of_card_le sub (Nat.le_of_not_gt h)
    have all : involved C = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨e, he, ne⟩ := used i
      exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, ne⟩⟩
    rw [eq, all, card_fin] at bound
    omega
  refine ⟨univ \ involved D, ?_, (free_iff _).mpr ⟨D, sub, hd, ?_⟩⟩
  · have card := card_sdiff_add_card_eq_card (subset_univ (involved D))
    rw [card_fin] at card
    omega
  · intro e he i hi
    by_contra ne
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, ne⟩⟩)

#print axioms update_vertex
#print axioms separate
#print axioms zero_of_endpoints
#print axioms free_iff
#print axioms forced_iff
#print axioms edge_iff
#print axioms thin
#print axioms essential_forces
#print axioms essential_subfamily
#print axioms dimension_zero
#print axioms same_least
#print axioms threshold
#print axioms one_short

end Faces
end EssentialCovers
