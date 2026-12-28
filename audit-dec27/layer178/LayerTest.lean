import GraphIsomorphism.Degree.Layers

noncomputable section
namespace GraphIsomorphism.Degree.Audit
open Equiv Finset PermGroups Pointwise Relation

variable {V : Type} [Fintype V] [DecidableEq V]
  {X Y : V → V → Bool} {v v' : V} {d : ℕ} {D : Finset V}
  {g h : Perm V} {H : Subgroup (Perm V)}

/-- Outside vertices with the same incoming column on the rows R. -/
def twins (X : V → V → Bool) (R : Finset V) (b : V) : Finset V :=
  {q | q ∉ R ∧ ∀ a ∈ R, X a q = X a b}

theorem mem_twins {R : Finset V} {b q : V} : q ∈ twins X R b ↔
    q ∉ R ∧ ∀ a ∈ R, X a q = X a b := mem_filter_univ q

section
variable {K : Subgroup (Perm V)} {R S : Finset V} {b : V}

/-- A description of the update for the source-side group. -/
structure Rows (X : V → V → Bool) (R : Finset V) (H K : Subgroup (Perm V)) : Prop where
  inv : Invariant H R
  free : ∀ a ∉ R, ∀ b ∉ R, swap a b ∈ H
  rule : ∀ k : Perm V, k ∈ K ↔ k ∈ H ∧ ∀ a ∈ R, ∀ b, X (k a) (k b) = X a b

omit [Fintype V] in
theorem Rows.down (r : Rows X R H K) : K ≤ H := fun k hk => ((r.rule k).mp hk).1

theorem Rows.switch (r : Rows X R H K) {a c : V}
    (ha : a ∈ twins X R b) (hc : c ∈ twins X R b) : swap a c ∈ fixing K R := by
  obtain ⟨na,ea⟩ := mem_twins.mp ha
  obtain ⟨nc,ec⟩ := mem_twins.mp hc
  have localFix (p : V) (hp : p ∈ R) : swap a c p = p :=
    swap_apply_of_ne_of_ne (fun e => na (e ▸ hp)) (fun e => nc (e ▸ hp))
  refine mem_fixing.mpr ⟨(r.rule _).mpr ⟨r.free _ na _ nc, fun p hp q => ?_⟩,localFix⟩
  rw [localFix p hp,swap_apply_def]
  split_ifs with qa qc
  · rw [qa,ec p hp,ea p hp]
  · rw [qc,ea p hp,ec p hp]
  · rfl

theorem Rows.orbit (r : Rows X R H K) (nb : b ∉ R) :
    orb (fixing K R) b = twins X R b := by
  ext q
  constructor
  · intro hq
    obtain ⟨k,hk,rfl⟩ := mem_orb.mp hq
    obtain ⟨mem,fixes⟩ := mem_fixing.mp hk
    refine mem_twins.mpr ⟨fun h => nb ((r.inv.smul_mem_iff (r.down mem)).mp h),fun a ha => ?_⟩
    exact (congrArg (X · _) (fixes a ha)).symm.trans (((r.rule k).mp mem).2 a ha b)
  · intro hq
    exact mem_orb.mpr ⟨swap b q,r.switch (mem_twins.mpr ⟨nb,fun _ _ => rfl⟩) hq,swap_apply_left b q⟩

theorem Rows.full (r : Rows X R H K) (b : V) :
    IsSection (Perm ↥(twins X R b)) (induced (fixing K R) (twins X R b)) := by
  let G := induced (fixing K R) (twins X R b)
  have all (f : Perm ↥(twins X R b)) : f ∈ G := by
    refine f.swap_induction_on G.one_mem fun e a c _ he => G.mul_mem ?_ he
    refine mem_induced.mpr ⟨swap a.val c.val,r.switch a.property c.property,fun x => ?_⟩
    change (swap a c x).val = swap a.val c.val x.val
    by_cases ea : x = a
    · subst x
      simp
    by_cases ec : x = c
    · subst x
      simp
    rw [swap_apply_of_ne_of_ne ea ec,
      swap_apply_of_ne_of_ne (mt Subtype.ext ea) (mt Subtype.ext ec)]
  exact IsSection.of_surjective G.subtype fun f => ⟨⟨f,all f⟩,rfl⟩

/-- Necessary and sufficient, with no symmetry or degree assumptions.
The action on an empty column outside S is never tested. -/
theorem Rows.criterion (r : Rows X R H K) (next : Invariant K S) (pos : 1 ≤ d)
    (old : InGamma d (induced H R)) :
    InGamma d (induced K S) ↔
      ∀ b ∈ S, b ∉ R → InGamma d (Perm ↥(twins X R b)) := by
  constructor
  · intro ok b hb nb
    have sub : twins X R b ⊆ S := by
      rw [← r.orbit nb]
      exact (next.mono fixing_le).orb_subset hb
    exact ((r.full b).trans (isSection_induced_of_subset fixing_le next sub)).inGamma ok
  · intro guard
    refine (madeOf_induced next (r.inv.mono r.down)).inGamma ?_
      ((isSection_induced_of_subset r.down r.inv le_rfl).inGamma old)
    apply inGamma_of_sections
    intro T inst simple test
    obtain ⟨b,hb,s⟩ := test.exists_orb
    by_cases prev : b ∈ R
    · have small : (orb (fixing K R) b).card ≤ d := by
        refine (card_le_card (t := {b}) fun q hq => ?_).trans pos
        obtain ⟨k,hk,rfl⟩ := mem_orb.mp hq
        exact mem_singleton.mpr ((mem_fixing.mp hk).2 b prev)
      exact (inGamma_of_degree_le _ (by rw [Nat.card_eq_finsetCard]; exact small)).isSection s
    · rw [r.orbit prev] at s
      exact (guard b hb prev).isSection (s.trans (isSection_subgroup _))

theorem large_degree {U : Type} [Fintype U] [DecidableEq U] (four : 4 ≤ d) :
    InGamma d (Perm U) ↔ Fintype.card U ≤ d := by
  constructor
  · intro h
    exact (isSection_subgroup (alternatingGroup U)).card_le_thickness.trans
      (h.thickness_le.trans (max_le le_rfl four))
  · intro small
    exact inGamma_of_sections fun _ _ _ h =>
      h.trans (isSection_perm (by rw [Nat.card_eq_fintype_card]; exact small))

end

/-- The only place where the update consumes the old coset and a solution.
The coset rewrite follows Degree/Layers.lean, lines 77–86 (CC0). -/
theorem source_rows (L : Layer X Y v v' d D g H)
    (mem : h ∈ (nextRows X Y v D g H).solution) :
    Rows X (reached X v D) H (groupOf (nextRows X Y v D g H).solution) := by
  have coset : (nextRows X Y v D g H).solution = _ :=
    isos_eq_smul_aut (x := fun p : V × V => X p.1 p.2) L.invariant.rows mem
  refine ⟨L.invariant,L.free,fun k => ?_⟩
  rw [coset, groupOf_smul, groupOf_coe]
  exact (mem_aut L.invariant.rows).trans <| and_congr_right fun _ =>
    ⟨fun h a ha b => h (a, b) (mem_product.2 ⟨ha, mem_univ b⟩), fun h p hp => h _ (mem_product.1 hp).1 _⟩

/-- Reuse the upstream theorem with the trivial degree bound only for
the four structural fields. Its large-parameter gamma field is discarded. -/
theorem step (L : Layer X Y v v' d D g H) (pos : 1 ≤ d)
    (mem : h ∈ (nextRows X Y v D g H).solution) :
    Layer X Y v v' d (reached X v D) (g * h) (groupOf (nextRows X Y v D g H).solution) ↔
    ∀ b ∈ reached X v (reached X v D), b ∉ reached X v D →
      InGamma d (Perm ↥(twins X (reached X v D) b)) := by
  have large : Layer X Y v v' (max d (Fintype.card V)) D g H :=
    ⟨L.eq,L.subset,L.invariant,L.free,L.gamma.mono (le_max_left ..)⟩
  have out := large.next (pos.trans (le_max_left ..))
    (fun _ => (card_le_univ _).trans (le_max_right ..)) mem
  have criterion := (source_rows L mem).criterion out.invariant pos L.gamma
  exact ⟨fun updated => criterion.mp updated.gamma,
    fun h => ⟨out.eq,out.subset,out.invariant,out.free,criterion.mpr h⟩⟩

theorem step_large (L : Layer X Y v v' d D g H) (four : 4 ≤ d)
    (mem : h ∈ (nextRows X Y v D g H).solution) :
    Layer X Y v v' d (reached X v D) (g * h) (groupOf (nextRows X Y v D g H).solution) ↔
    ∀ b ∈ reached X v (reached X v D), b ∉ reached X v D →
      (twins X (reached X v D) b).card ≤ d := by
  simp only [step L (by omega : 1 ≤ d) mem,large_degree four,Fintype.card_coe]

#print axioms Rows.down
#print axioms Rows.switch
#print axioms Rows.orbit
#print axioms Rows.full
#print axioms Rows.criterion
#print axioms large_degree
#print axioms source_rows
#print axioms step
#print axioms step_large
end GraphIsomorphism.Degree.Audit
