import Size

/- Exact cost of a three-literal input with an injective clause map.
Whole clauses remain ordered triples throughout. -/
namespace Trim173.Count
open DepthHierarchy ProofSystems
variable {A : ThreeCNF} {name : A.Var → ℕ} {F : CNF ℕ}

def row (A : ThreeCNF) (name : A.Var → ℕ) (c : A.Clause) : Clause ℕ :=
  (A.clause c).map fun l => (name l.1,l.2)

theorem row_inj (unique : Function.Injective A.clause) (inj : Function.Injective name) :
    Function.Injective (row A name) := by
  have f : Function.Injective (fun l : Literal A.Var => (name l.1,l.2)) :=
    fun _ _ e => Prod.ext (inj (congrArg Prod.fst e)) (congrArg (fun u : Literal ℕ => u.2) e)
  exact (List.map_injective_iff.mpr f).comp unique

theorem exact_count (unique : Function.Injective A.clause) (h : A.Renamed name F) :
    F.toFinset.card = Nat.card A.Clause := by
  let f : A.Clause → ↥F.toFinset := fun c =>
    ⟨row A name c,List.mem_toFinset.mpr ((h.mem_iff _).mpr ⟨c,rfl⟩)⟩
  have fi : Function.Injective f := fun _ _ e =>
    row_inj unique h.injective (congrArg Subtype.val e)
  have fs : Function.Surjective f := by
    rintro ⟨C,m⟩
    obtain ⟨c,e⟩ := (h.mem_iff _).mp (List.mem_toFinset.mp m)
    exact ⟨c,Subtype.ext e⟩
  have count := Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)
  have rhs : Nat.card (↥F.toFinset) = F.toFinset.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact rhs.symm.trans count.symm

theorem minimum_iff (unique : Function.Injective A.clause) (h : A.Renamed name F) :
    F.size = Nat.card A.Clause * 3 ↔ F.Nodup := by
  rw [lengths h, ← exact_count unique h, List.card_toFinset, List.nodup_iff_length_dedup_eq]
  omega

/-- All attainable input lengths for a fixed injective naming. -/
theorem sizes (unique : Function.Injective A.clause) (inj : Function.Injective name)
    (seed : A.Clause) (s : ℕ) :
    (∃ G : CNF ℕ, A.Renamed name G ∧ G.size = s) ↔
      ∃ r : ℕ, s = (Nat.card A.Clause + r) * 3 := by
  classical
  constructor
  · rintro ⟨G,h,rfl⟩
    have le : Nat.card A.Clause ≤ G.length :=
      (exact_count unique h).symm.le.trans (List.toFinset_card_le G)
    exact ⟨G.length - Nat.card A.Clause,by rw [Nat.add_sub_of_le le, lengths h]⟩
  · rintro ⟨r,rfl⟩
    let L := (Fintype.ofFinite A.Clause).elems.toList
    have all (x : A.Clause) : x ∈ L := by simp [L,(Fintype.ofFinite A.Clause).complete]
    let G := (L.map (row A name)) ++ List.replicate r (row A name seed)
    have h : A.Renamed name G := by
      refine ⟨inj,fun C => ?_⟩
      constructor
      · intro m
        rcases List.mem_append.mp m with inL | extra
        · obtain ⟨c,_,e⟩ := List.mem_map.mp inL
          exact ⟨c,e⟩
        · exact ⟨seed,(List.eq_of_mem_replicate extra).symm⟩
      · rintro ⟨c,rfl⟩
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,all c,rfl⟩)
    have sizeL : L.length = Nat.card A.Clause := by
      let _ := Fintype.ofFinite A.Clause
      rw [Nat.card_eq_fintype_card]
      exact Finset.length_toList _
    refine ⟨G,h,?_⟩
    simp only [lengths h, G, List.length_append, List.length_map,
      List.length_replicate, sizeL]

#print axioms row_inj
#print axioms exact_count
#print axioms minimum_iff
#print axioms sizes
end Trim173.Count
