import Std
set_option autoImplicit false
namespace Blocks

variable {X : Type} {t : Nat}
abbrev Point (X : Type) := X → Prop
abbrev Family (X : Type) (t : Nat) := Fin t → X → Prop

def OneProduct (B : Family X t) (P : Point X → Prop) : Prop :=
  ∃ H : Fin t → Point X → Prop,
    (∀ i x y, (∀ v, ¬ B i v → (x v ↔ y v)) → H i x → H i y) ∧
    ∀ x, P x ↔ ∀ i, H i x

def Markers (p : X → Fin t) (x : Point X) : Prop :=
  ∃ j, ∀ v, x v ↔ p v = j

def Same (B : Family X t) (p : X → Fin t) : Prop :=
  ∃ f : Fin t → Fin t, (∀ i j, f i = f j → i = j) ∧
    ∀ i v, B i v ↔ p v = f i

private theorem onto (f : Fin t → Fin t) (inj : ∀ i j, f i = f j → i = j)
    (j : Fin t) : ∃ i, f i = j := by
  have nd : ((List.finRange t).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_finRange t).imp (fun {a b} h eq => h (inj a b eq))
  by_cases h : j ∈ (List.finRange t).map f
  · obtain ⟨i, _, eq⟩ := List.mem_map.mp h
    exact ⟨i,eq⟩
  have large := (List.nodup_cons.mpr ⟨h, nd⟩).length_le_of_subset
    (show j :: (List.finRange t).map f ⊆ List.finRange t from fun {_} _ => List.mem_finRange _)
  simp at large
  omega

private theorem third (ht : 3 ≤ t) (i j : Fin t) : ∃ k : Fin t, k ≠ i ∧ k ≠ j := by
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  let c : Fin t := ⟨2, by omega⟩
  by_cases h : a ≠ i ∧ a ≠ j
  · exact ⟨a,h⟩
  by_cases g : b ≠ i ∧ b ≠ j
  · exact ⟨b,g⟩
  exact ⟨c, by simp [a,b,c,Fin.ext_iff] at h g ⊢ <;> omega⟩

/-- Each full partition into at least three nonempty blocks is essential
for the one-product test, even among arbitrary disjoint partial blocks. -/
theorem uniqueObstruction (p : X → Fin t) (B : Family X t) (ht : 3 ≤ t)
    (full : ∀ i, ∃ v, p v = i)
    (disjoint : ∀ i j v, B i v → B j v → i = j) :
    OneProduct B (Markers p) ↔ ¬ Same B p := by
  classical
  constructor
  · rintro ⟨H,locality,exactly⟩ ⟨f,_,same⟩
    have zero : Markers p (fun _ => False) := by
      apply (exactly _).2
      intro i
      apply locality i (fun v => p v = f i)
      · intro v hv
        exact iff_false_intro (fun eq => hv ((same i v).2 eq))
      · exact (exactly _).1 ⟨f i,fun _ => Iff.rfl⟩ i
    obtain ⟨j,hj⟩ := zero
    obtain ⟨v,hv⟩ := full j
    exact (hj v).2 hv
  · intro different
    let H := fun (i : Fin t) (x : Point X) => ∃ j, ∀ v, ¬B i v → (x v ↔ p v = j)
    refine ⟨H, ?_, ?_⟩
    · rintro i x y agree ⟨j,hj⟩
      exact ⟨j,fun v off => (agree v off).symm.trans (hj v off)⟩
    intro x
    constructor
    · rintro ⟨j,hj⟩ i
      exact ⟨j,fun v _ => hj v⟩
    intro all
    apply Classical.byContradiction
    intro missing
    let f := fun i => Classical.choose (all i)
    have agree : ∀ i v, ¬B i v → (x v ↔ p v = f i) := fun i => Classical.choose_spec (all i)
    have inj : ∀ i j, f i = f j → i = j := by
      intro i j eq
      apply Classical.byContradiction
      intro ne
      apply missing
      refine ⟨f i, fun v => ?_⟩
      by_cases h : B i v
      · rw [eq]
        exact agree j v (fun h' => ne (disjoint i j v h h'))
      exact agree i v h
    have empty : ∀ v, ¬x v := by
      intro v hv
      obtain ⟨i,hi⟩ := onto f inj (p v)
      have must : ∀ j, j ≠ i → B j v := by
        intro j ne
        exact Classical.byContradiction (fun h => ne (inj j i (((agree j v h).1 hv).symm.trans hi.symm)))
      obtain ⟨j,hj,_⟩ := third ht i i
      obtain ⟨k,hk,hkj⟩ := third ht i j
      exact hkj (disjoint k j v (must k hk) (must j hj))
    have contains : ∀ i v, p v = f i → B i v :=
      fun i v eq => Classical.byContradiction fun h => empty v ((agree i v h).2 eq)
    apply different
    refine ⟨f,inj,fun i v => ⟨?_, contains i v⟩⟩
    intro hv
    obtain ⟨j,hj⟩ := onto f inj (p v)
    rw [disjoint i j v hv (contains j v hj.symm)]
    exact hj.symm

#print axioms uniqueObstruction
end Blocks
