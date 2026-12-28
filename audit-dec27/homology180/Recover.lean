import Grid

/-! Use the original graph relation and bilinear form to state the conclusion.
The descriptions of the parity classes and the existence of simultaneous
small representatives are explicit hypotheses. -/
namespace MappingClasses.Hardness.Audit180
open Finset Sum Edge180
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup X]

def occurs (f : Features ι) (e : ι × ι) : Prop :=
  match f with
  | inl (inl i) => e.1 = i
  | inl (inr j) => e.2 = j
  | inr b => e = b

theorem read_unit (e : ι × ι) (f : Features ι) :
    parity (measure (fun b => if b = e then 1 else 0) f) = -1 ↔ occurs f e := by
  rcases e with ⟨i,j⟩
  rcases f with (k|k)|b
  · by_cases h : k = i
    · subst k; simp [measure, row, occurs, parity]
    · simp [measure, row, occurs, parity, h, Ne.symm h]
  · by_cases h : k = j
    · subst k; simp [measure, col, occurs, parity]
    · simp [measure, col, occurs, parity, h, Ne.symm h]
  · simp [measure, occurs, parity, eq_comm (a := b)]
    split <;> simp_all

omit [Fintype ι] [DecidableEq ι] in
theorem different [Nontrivial ι] (f g : Features ι)
    (same : ∀ e, occurs f e ↔ occurs g e) : f = g := by
  obtain ⟨a,b,ne⟩ := exists_pair_ne ι
  rcases f with (i|i)|⟨i,j⟩ <;> rcases g with (k|k)|⟨k,l⟩ <;>
    simp only [occurs] at same
  · exact congrArg (fun x => inl (inl x)) ((same (i,a)).mp rfl)
  · exact False.elim (ne (((same (i,a)).mp rfl).trans ((same (i,b)).mp rfl).symm))
  · exact False.elim (ne ((congrArg Prod.snd ((same (i,a)).mp rfl)).trans
      (congrArg Prod.snd ((same (i,b)).mp rfl)).symm))
  · exact False.elim (ne (((same (a,i)).mp rfl).trans ((same (b,i)).mp rfl).symm))
  · exact congrArg (fun x => inl (inr x)) ((same (a,i)).mp rfl)
  · exact False.elim (ne ((congrArg Prod.fst ((same (a,i)).mp rfl)).trans
      (congrArg Prod.fst ((same (b,i)).mp rfl)).symm))
  · exact False.elim (ne ((congrArg Prod.snd ((same (k,a)).mpr rfl)).trans
      (congrArg Prod.snd ((same (k,b)).mpr rfl)).symm))
  · exact False.elim (ne ((congrArg Prod.fst ((same (a,k)).mpr rfl)).trans
      (congrArg Prod.fst ((same (b,k)).mpr rfl)).symm))
  · exact congrArg inr ((same (i,j)).mp rfl)

def Complete (u : Features ι → Sign X) :=
  (∀ a, ∃ x, realizes u x (measure a)) ∧
  ∀ x, ∃ a, realizes u x (measure a) ∧ ∀ i, -1 ≤ measure a i ∧ measure a i ≤ 1

theorem visible [Nontrivial ι] {u : Features ι → Sign X} (cover : Complete u) :
    (∀ i, (u i).active) ∧ Function.Injective (fun i => (u i).val) := by
  constructor
  · intro f
    obtain ⟨a⟩ := (inferInstance : Nonempty ι)
    obtain ⟨e,he⟩ : ∃ e, occurs f e := by
      rcases f with (i|i)|b
      · exact ⟨(i,a),rfl⟩
      · exact ⟨(a,i),rfl⟩
      · exact ⟨b,rfl⟩
    obtain ⟨x,h⟩ := cover.1 (fun b => if b = e then 1 else 0)
    exact ⟨x,(h f).symm.trans ((read_unit e f).mpr he)⟩
  · intro i j eq
    apply different i j
    intro e
    obtain ⟨x,h⟩ := cover.1 (fun b => if b = e then 1 else 0)
    change (u i).val = (u j).val at eq
    rw [← read_unit, ← read_unit, h, h, eq]

def values (D : ι × ι → ℕ) (u : Features ι → Sign X) (x : X) : Set ℤ :=
  {q | ∃ a, realizes u x (measure a) ∧ 2 * matrixForm D a a = q}

theorem values_eq (D : ι × ι → ℕ) (u : Features ι → Sign X) (x : X) :
    values D u x = fibre (fun y => ∃ a, measure a = y) (weights D) u x := by
  ext q
  constructor
  · rintro ⟨a,r,h⟩
    rw [expand] at h
    exact ⟨measure a,⟨a,rfl⟩,r,h⟩
  · rintro ⟨_,⟨a,rfl⟩,r,h⟩
    exact ⟨a,r,by rw [expand]; exact h⟩

theorem recover_graph [Fintype X] {n : ℕ} (two : 2 ≤ n)
    {G H : GraphCode} (lg : G.1 ≤ n) (lh : H.1 ≤ n)
    {u v : Features (Fin n) → Sign X} (hu : Complete u) (hv : Complete v)
    (same : ∀ x : X, ∃ m, IsLeast (values (graphMatrix G n) u x) m ∧
      IsLeast (values (graphMatrix H n) v x) m) : Isomorphic G H := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  simp only [values_eq] at same
  have matched := recover_minima (visible hv).1 (visible hu).1 (visible hv).2 (visible hu).2
    (positive H n) (positive G n) (fun y => ∃ a, measure a = y) (fun y => ∃ a, measure a = y)
    (fun x => by obtain ⟨a,ha,s⟩ := hv.2 x; exact ⟨measure a,⟨a,rfl⟩,ha,s⟩)
    (fun x => by obtain ⟨a,ha,s⟩ := hu.2 x; exact ⟨measure a,⟨a,rfl⟩,ha,s⟩)
    (fun x => by obtain ⟨m,l,r⟩ := same x; exact ⟨m,r,l⟩)
  obtain ⟨σ,τ,h⟩ := grid (fun e => (graphMatrix_bounds e).1) v u hv.1
    (fun x => by obtain ⟨a,r,_⟩ := hu.2 x; exact ⟨a,r⟩) matched
  exact isomorphic_of_perm lg lh h

#print axioms read_unit
#print axioms different
#print axioms visible
#print axioms values_eq
#print axioms recover_graph
end MappingClasses.Hardness.Audit180
