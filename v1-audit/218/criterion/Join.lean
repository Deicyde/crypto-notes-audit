/- Two copies of the equations on disjoint variables. Merge one designated pair. -/
noncomputable section
open Finset
namespace EssentialCovers
namespace Bridge
variable {K : Type} [Field K] {n : ℕ} {C : Finset (Equation K n)} {e : Equation K n}

def west (q : Equation K n) : Equation K (n+n) :=
  ⟨Fin.append q.coeff (fun _ : Fin n => 0), q.rhs⟩

def east (q : Equation K n) : Equation K (n+n) :=
  ⟨Fin.append (fun _ : Fin n => 0) q.coeff, q.rhs⟩

def both (q : Equation K n) : Equation K (n+n) :=
  ⟨Fin.append q.coeff q.coeff, q.rhs + q.rhs⟩

def splice (C : Finset (Equation K n)) (e : Equation K n) :=
  insert (both e) (((C.erase e).image west) ∪ ((C.erase e).image east))

theorem covers_splice (h : IsCover C) : IsCover (splice C e) := by
  intro y hy
  obtain ⟨q,hq,eq⟩ := h (fun i => y (Fin.castAdd n i)) (fun i => hy _)
  obtain ⟨r,hr,er⟩ := h (fun i => y (Fin.natAdd n i)) (fun i => hy _)
  by_cases a : q = e
  · by_cases b : r = e
    · subst q r
      refine ⟨both e, mem_insert_self _ _, ?_⟩
      simp only [Equation.Holds, both, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      exact congrArg₂ (· + ·) eq er
    · refine ⟨east r, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨b,hr⟩))), ?_⟩
      simpa only [Equation.Holds, east, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        zero_mul, sum_const_zero, zero_add] using er
  · refine ⟨west q, mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_erase.mpr ⟨a,hq⟩))), ?_⟩
    simpa only [Equation.Holds, west, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      zero_mul, sum_const_zero, add_zero] using eq

theorem sum_support {L R : Finset (Equation K n)} {J : Finset (Equation K (n+n))}
    (hl : ∀ q ∈ L, west q ∈ J ∨ both q ∈ J)
    (hr : ∀ q ∈ R, east q ∈ J ∨ both q ∈ J) :
    #(involved L) + #(involved R) ≤ #(involved J) := by
  have dl : (involved L).image (Fin.castAdd n) ⊆ involved J := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,c⟩ := mem_involved.mp hx
    apply mem_involved.mpr
    rcases hl q hq with a|a
    · exact ⟨_,a,by simpa [west] using c⟩
    · exact ⟨_,a,by simpa only [both, Fin.append_left, Fin.append_right] using c⟩
  have dr : (involved R).image (Fin.natAdd n) ⊆ involved J := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,c⟩ := mem_involved.mp hx
    apply mem_involved.mpr
    rcases hr q hq with a|a
    · exact ⟨_,a,by simpa only [east, Fin.append_right] using c⟩
    · exact ⟨_,a,by simpa only [both, Fin.append_left, Fin.append_right] using c⟩
  have dd : Disjoint ((involved L).image (Fin.castAdd n)) ((involved R).image (Fin.natAdd n)) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,eq⟩ := mem_image.mp hj
    have := congrArg Fin.val eq
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have count := card_le_card (union_subset dl dr)
  rw [card_union_of_disjoint dd, card_image_of_injective _ (Fin.castAdd_injective _ _),
    card_image_of_injective _ (Fin.natAdd_injective _ _)] at count
  exact count

theorem splice_count (he : e ∈ C) (all : 2 * #C ≤ #(involved C) + 1)
    (proper : ∀ U ⊂ C, 2 * #U ≤ #(involved U)) :
    ∀ J ⊆ splice C e, 2 * #J ≤ #(involved J) := by
  intro J hJ
  let A := (C.erase e).filter (fun q => west q ∈ J)
  let B := (C.erase e).filter (fun q => east q ∈ J)
  have ha : A ⊆ C.erase e := filter_subset _ _
  have hb : B ⊆ C.erase e := filter_subset _ _
  have la (q) (hq : q ∈ A) : west q ∈ J := (mem_filter.mp hq).2
  have rb (q) (hq : q ∈ B) : east q ∈ J := (mem_filter.mp hq).2
  let R := A.image west ∪ B.image east
  have bound : #R ≤ #A + #B :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have rest (z) (hz : z ∈ J) : z = both e ∨ z ∈ R := by
    rcases mem_insert.mp (hJ hz) with h|h
    · exact Or.inl h
    right
    rcases mem_union.mp h with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image_of_mem _ (show q ∈ A from mem_filter.mpr ⟨hq,hz⟩))
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem _ (show q ∈ B from mem_filter.mpr ⟨hq,hz⟩))
  have plus (U : Finset (Equation K n)) (hu : U ⊆ C.erase e) :
      2 * #U + 1 ≤ #(involved (insert e U)) := by
    have inc : insert e U ⊆ C := insert_subset he (hu.trans (erase_subset _ _))
    have nc := card_insert_of_notMem (show e ∉ U from fun h => notMem_erase _ _ (hu h))
    obtain eq | lt := inc.eq_or_ssubset
    · rw [eq] at nc ⊢
      omega
    · have := proper _ lt
      omega
  by_cases h : both e ∈ J
  · have sub : J ⊆ insert (both e) R := fun z hz => mem_insert.mpr (rest z hz)
    have size := (card_le_card sub).trans (card_insert_le _ _)
    have left := plus A ha
    have right := plus B hb
    have width := sum_support (L := insert e A) (R := insert e B) (J := J)
      (by intro q hq; rcases mem_insert.mp hq with rfl|u; exact .inr h; exact .inl (la q u))
      (by intro q hq; rcases mem_insert.mp hq with rfl|u; exact .inr h; exact .inl (rb q u))
    omega
  · have sub : J ⊆ R := fun z hz => (rest z hz).resolve_left (fun eq => h (eq ▸ hz))
    have size := card_le_card sub
    have left := proper A (Finset.ssubset_of_subset_of_ssubset ha (erase_ssubset he))
    have right := proper B (Finset.ssubset_of_subset_of_ssubset hb (erase_ssubset he))
    have width := sum_support (L := A) (R := B) (J := J)
      (fun q hq => .inl (la q hq)) (fun q hq => .inl (rb q hq))
    omega

/-- The hypothesis only rules out covers whose every subfamily uses two
    variables per row. It imposes no irredundancy or properness condition. -/
def Weak (K : Type) [Field K] (n : ℕ) : Prop :=
  ∀ U : Finset (Equation K n), (∀ J ⊆ U, 2 * #J ≤ #(involved J)) → ¬ IsCover U

/-- A tight proper subfamily misses a face. All subsets of the complementary
    equations retain at least two variables per row on that face. -/
theorem proper_count (weak : Weak K n) (h : IsCover C)
    (min : ∀ D ⊂ C, ¬ IsCover D) (room : ∀ J ⊆ C, 2 * #J ≤ #(involved J) + 1)
    (D) (hd : D ⊂ C) : 2 * #D ≤ #(involved D) := by
  by_contra! small
  obtain ⟨x,hx,miss⟩ := not_isCover_iff.mp (min D hd)
  refine weak _ ?_ (h.freeze hx miss)
  intro V hv
  obtain ⟨J,hj,rfl⟩ := subset_image_iff.mp hv
  obtain ⟨inside,disjoint⟩ := subset_sdiff.mp hj
  have bound := room (J ∪ D) (union_subset inside hd.1)
  rw [card_union_of_disjoint disjoint, involved, union_biUnion, ← card_sdiff_add_card] at bound
  have loss := card_image_le (s := J) (f := freeze (involved D) x)
  rw [involved_image_freeze]
  unfold involved at *
  omega

/-- The weaker tests at n and 2n imply the sharp test at n over the same field. -/
theorem upgrade (weak : Weak K n) (twice : Weak K (n+n)) (cover : IsCover C) :
    ∃ J ⊆ C, Crowded J := by
  classical
  by_contra! bad
  have room (J) (hj : J ⊆ C) : 2 * #J ≤ #(involved J) + 1 := by
    have := bad J hj
    unfold Crowded at this
    omega
  obtain ⟨U,hu,least⟩ := exists_min_image (C.powerset.filter IsCover) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,cover⟩⟩
  obtain ⟨inc,h⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp inc
  have min (D) (hd : D ⊂ U) (c : IsCover D) : False :=
    (card_lt_card hd).not_ge (least D (mem_filter.mpr ⟨mem_powerset.mpr (hd.1.trans sub),c⟩))
  obtain ⟨e,he⟩ := h.nonempty
  exact twice _ (splice_count he (room U sub)
    (proper_count weak h min (fun _ s => room _ (s.trans sub)))) (covers_splice h)

end Bridge
end EssentialCovers
end
