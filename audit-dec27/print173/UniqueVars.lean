import Helpers

/- Unique variable words on the actual unfiltered one-step loops. The
bounds, including zero, need no restrictions. Only input variable and
clause identifiers, not clause contents, need to be distinct. -/
namespace Print173
open DepthHierarchy DepthHierarchy.Listing
variable {L : Listing ℕ}

theorem unique_tables (hv : L.1.Nodup) (hc : (L.2.map Prod.fst).Nodup) (q : ℕ) :
    (tables q L).Nodup := by
  have labels : (L.2.map fun c => [2, c.1]).Nodup := by
    have inj : Function.Injective (fun y : ℕ => [2, y]) := by intro x y h; simpa using h
    simpa only [List.map_map, Function.comp_def] using hc.map inj
  unfold tables
  refine unique_cat (unique_cat (unique_cat (by simp) (hv.map ?_) ?_) labels ?_)
    (unique_loop (unique_chains hv hc) ?_ ?_) ?_
  · intro x y h
    simpa using h
  · simp
  · simp only [List.mem_append, List.mem_map, List.mem_singleton]
    grind only
  · intro ch
    apply List.nodup_range.map
    intro x y h
    simpa using h
  · simp only [List.mem_map]
    grind only
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton]
    grind only

private theorem bool_code {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem unique_vars (hv : L.1.Nodup) (hc : (L.2.map Prod.fst).Nodup) (q K : ℕ) :
    (liftedVars q K L).Nodup := by
  have chainsOK := unique_chains hv hc
  have flags : bools.Nodup := by simp [bools]
  unfold liftedVars
  refine unique_cat (unique_cat (unique_cat (unique_cat ?_ ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  · refine unique_flat (unique_tables hv hc q) ?_ ?_
    · intro table
      refine unique_flat List.nodup_range ?_ ?_
      · intro r
        apply List.nodup_range.map
        intro x y h
        simpa using h
      · simp only [List.mem_map]
        grind only
    · simp only [List.mem_flatMap, List.mem_map]
      grind only
  · refine unique_flat hv ?_ ?_
    · intro y
      apply List.nodup_range.map
      intro a b h
      simpa using h
    · simp only [List.mem_map]
      grind only
  · simp only [List.mem_flatMap, List.mem_map]
    grind only
  · refine unique_loop hc ?_ ?_
    · intro c
      refine unique_flat List.nodup_range ?_ ?_
      · intro j
        refine unique_flat List.nodup_range ?_ ?_
        · intro i
          apply List.nodup_range.map
          intro a b h
          simpa using h
        · simp only [List.mem_map]
          grind only
      · simp only [List.mem_flatMap, List.mem_map]
        grind only
    · simp only [List.mem_flatMap, List.mem_map]
      grind only
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    grind only
  · refine unique_loop chainsOK ?_ ?_
    · intro ch
      refine unique_flat List.nodup_range ?_ ?_
      · intro i
        refine unique_flat List.nodup_range ?_ ?_
        · intro r
          apply List.nodup_range.map
          intro a b h
          simpa using h
        · simp only [List.mem_map]
          grind only
      · simp only [List.mem_flatMap, List.mem_map]
        grind only
    · simp only [List.mem_flatMap, List.mem_map]
      grind only
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    grind only
  · refine unique_loop chainsOK ?_ ?_
    · intro ch
      refine unique_flat List.nodup_range ?_ ?_
      · intro i
        refine unique_flat flags ?_ ?_
        · intro flag
          refine unique_flat List.nodup_range ?_ ?_
          · intro r
            apply List.nodup_range.map
            intro a b h
            simpa using h
          · simp only [List.mem_map]
            grind only
        · intro f g t h h'
          apply bool_code
          simp only [List.mem_flatMap, List.mem_map] at h h'
          grind only
      · simp only [List.mem_flatMap, List.mem_map]
        grind only
    · simp only [List.mem_flatMap, List.mem_map]
      grind only
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    grind only

theorem filtered_vars (hv : L.1.Nodup) (hc : (L.2.map Prod.fst).Nodup) (q K : ℕ) :
    ((liftedVars q K L).filter (keepWord q)).Nodup :=
  (unique_vars hv hc q K).filter _

#print axioms unique_tables
#print axioms unique_vars
#print axioms filtered_vars
end Print173
