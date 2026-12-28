noncomputable section
namespace Path141
open TractableCSP TractableCSP.PathTest Var Finset Classical

variable {k : ℕ} {Γ : ConstraintLanguage D} [Fintype (Var k)]

def leaf (i : Fin k) : Var k := x (i.val+1) (by omega) (by omega)

theorem card_leaves : (vars (zeroLeaves : Part k)).card = k := by
  have inj : Function.Injective (leaf (k := k)) := by
    intro i j h
    simp only [leaf, Var.x.injEq, Nat.add_right_cancel_iff] at h
    exact Fin.ext h
  have scope : vars (zeroLeaves : Part k) = univ.image leaf := by
    ext v
    rw [mem_vars,mem_image]
    cases v with
    | x i lo hi =>
      have id : (i-1)+1 = i := by omega
      exact iff_of_true (by simp [zeroLeaves]) ⟨⟨i-1,by omega⟩,mem_univ _,by simp [leaf,id]⟩
    | a i lo hi => simp [zeroLeaves,leaf]
  rw [scope,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

def marked (S : Finset (Var k)) (i : ℕ) := ∃ l h, x i l h ∈ S

def paint (S : Finset (Var k)) (i : ℕ) : D := if marked S i then 1 else 0

theorem row_for (hk : 3 ≤ k) (S : Finset (Var k)) :
    ∃ s : Var k → D, S ⊆ vars zeroLeaves →
      (∀ v ∈ vars zeroLeaves, s v = raw 0 1 S v) ∧
      (S ≠ ∅ → Legal hk (fun v => some (s v))) := by
  by_cases hit : ∃ j, marked S j
  · obtain ⟨j,pick⟩ := hit
    obtain ⟨lo,hi,memj⟩ := pick
    have hitj : marked S j := ⟨lo,hi,memj⟩
    have selected : paint S j ≠ 0 := by simp [paint,hitj]
    obtain ⟨s,ok,val⟩ := nonzero_completion hk (paint S) ⟨j,lo,hi,selected⟩
    refine ⟨s,fun _ => ⟨?_,fun _ => ok⟩⟩
    intro v mem
    cases v with
    | x i l h =>
      have eq : marked S i ↔ x i l h ∈ S :=
        ⟨fun ⟨_,_,m⟩ => m,fun m => ⟨l,h,m⟩⟩
      rw [val,raw,paint,eq]
      split_ifs <;> rfl
    | a i l h => simp [zeroLeaves] at mem
  · refine ⟨raw 0 1 S,fun sub => ⟨fun _ _ => rfl,fun ne => ?_⟩⟩
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr ne
    have leafMem := sub hv
    cases v with
    | x i l h => exact False.elim (hit ⟨i,l,h,hv⟩)
    | a i l h => simp [zeroLeaves] at leafMem

theorem survives (hk : 3 ≤ k) (I : Instance Γ (Var k))
    (part : ∀ m y, y ∈ partialSolutions m I ↔ (vars y).card ≤ m ∧ Legal hk y)
    (full : ∀ s, good I s ↔ Legal hk (fun v => some (s v))) (d j : ℕ) :
    zeroLeaves ∈ rounds I k d j := by
  let T := vars (zeroLeaves : Part k)
  let g := fun S => Classical.choose (row_for hk S)
  have spec := fun S => Classical.choose_spec (row_for hk S)
  have cube : ∀ S ⊆ T, ∀ v ∈ T, g S v = raw 0 1 S v := fun S sub => (spec S sub).1
  have sol : ∀ S ⊆ T, S ≠ ∅ → good I (g S) :=
    fun S sub ne => (full _).mpr ((spec S sub).2 ne)
  have eq : target T g = zeroLeaves := by
    funext v
    by_cases hv : v ∈ T
    · have val := cube ∅ (empty_subset _) v hv
      rw [target,tupleOn,TractableCSP.restrict,ite_eq_left hv,val]
      cases v with
      | x i l h => simp [zeroLeaves,raw]
      | a i l h => simp [T,zeroLeaves] at hv
    · have no : zeroLeaves v = none := by simpa [T] using hv
      simp [target,tupleOn,TractableCSP.restrict,hv,no]
  have size : T.card = k := card_leaves
  have allowed : target T g ∈ partialSolutions T.card I := by
    rw [eq,size,part]
    exact ⟨card_leaves.le,zero_legal hk⟩
  have h := all_rounds I T g 0 1 cube sol allowed d j
  rwa [eq,size] at h

#print axioms card_leaves
#print axioms row_for
#print axioms survives
end Path141
end
