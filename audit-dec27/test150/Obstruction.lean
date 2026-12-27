import Std

/- Index the variables and cubic monomials separately by natural numbers.
   An incidence list records the monomials containing a particular variable. -/
namespace Audit150

theorem inject_count {xs ys : List Nat} (nd : xs.Nodup) (f : Nat → Nat)
    (inj : ∀ i j, f i = f j → i = j) (land : ∀ i ∈ xs, f i ∈ ys) :
    xs.length ≤ ys.length := by
  have lift (zs : List Nat) (h : zs.Nodup) : (zs.map f).Nodup := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro bad
      obtain ⟨w, hw, eq⟩ := List.mem_map.mp bad
      exact h.1 ((inj w z eq) ▸ hw)
  have sub : xs.map f ⊆ ys := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact land i hi
  simpa only [List.length_map] using (lift xs nd).length_le_of_subset sub

/-- A coordinate restriction embeds the degree-three incidence structure.
    The source list may include additional monomials and variables. -/
structure IncidenceEmbedding (tc : List Nat) (ti si : Nat → List Nat) where
  variableMap : Nat → Nat
  monomialMap : Nat → Nat
  vi : ∀ i j, variableMap i = variableMap j → i = j
  mi : ∀ i j, monomialMap i = monomialMap j → i = j
  keep : ∀ c ∈ tc, ∀ j ∈ ti c, monomialMap j ∈ si (variableMap c)

/-- gt is a lower bound on target group length and gs an upper bound on source
    group length. hs bounds the number of groups in one source block. -/
theorem necessary {tc sc : List Nat} {ti si : Nat → List Nat} {gt gs hs : Nat}
    (rename : IncidenceEmbedding tc ti si)
    (nonempty : ∃ c, c ∈ tc) (nd : tc.Nodup)
    (many : ∀ c ∈ tc, (ti c).Nodup ∧ gt*gt ≤ (ti c).length)
    (coeff : ∀ c ∈ sc, (si c).length ≤ gs*gs)
    (other : ∀ c, c ∉ sc → (si c).length ≤ hs*gs)
    (gap : hs*gs < gt*gt) :
    (∀ c ∈ tc, rename.variableMap c ∈ sc) ∧ tc.length ≤ sc.length ∧ gt ≤ gs := by
  have enough (c : Nat) (hc : c ∈ tc) : gt*gt ≤ (si (rename.variableMap c)).length :=
    Nat.le_trans (many c hc).2 (inject_count (many c hc).1 rename.monomialMap
      rename.mi (rename.keep c hc))
  have forced (c : Nat) (hc : c ∈ tc) : rename.variableMap c ∈ sc := by
    apply Classical.byContradiction
    intro bad
    exact Nat.not_le_of_lt gap (Nat.le_trans (enough c hc) (other _ bad))
  obtain ⟨c, hc⟩ := nonempty
  exact ⟨forced, inject_count nd rename.variableMap rename.vi forced,
    Nat.mul_self_le_mul_self_iff.mp (Nat.le_trans (enough c hc) (coeff _ (forced c hc)))⟩

#print axioms inject_count
#print axioms necessary

end Audit150
