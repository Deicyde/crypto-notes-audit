import Corner

namespace Audit166

abbrev Mask (A : Type) := A → Prop
variable {A : Type}
def inc (S T : Mask A) := ∀ i, S i → T i
def hit (S T : Mask A) := ∃ i, S i ∧ T i

open Classical in
noncomputable def hits (T : Mask A) : List (Mask A) → Nat
  | [] => 0
  | S :: L => if hit S T then hits T L + 1 else hits T L

theorem hit_all (L : List (Mask A)) (T : Mask A) (h : ∀ S ∈ L, hit S T) :
    hits T L = L.length := by
  induction L with
  | nil => rfl
  | cons S L ih =>
    rw [hits,ite_eq_left (h S (by simp)),ih (fun R m => h R (by simp [m]))]
    rfl

theorem hit_all_but_one (L : List (Mask A)) (T S : Mask A) (dis : L.Nodup) (m : S ∈ L)
    (miss : ¬hit S T) (other : ∀ R ∈ L, R ≠ S → hit R T) : hits T L + 1 = L.length := by
  induction L with
  | nil => contradiction
  | cons R L ih =>
    obtain ⟨rm,d⟩ := List.nodup_cons.mp dis
    rcases List.mem_cons.mp m with eq|m
    · subst R
      have every (R : Mask A) (mr : R ∈ L) := other R (by simp [mr]) (by intro e; exact rm (e ▸ mr))
      rw [hits,ite_eq_right miss,hit_all _ _ every]; rfl
    · have rs : R ≠ S := by intro e; exact rm (e.symm ▸ m)
      rw [hits,ite_eq_left (other R (by simp) rs),ih d m (fun U h => other U (by simp [h]))]
      rfl

/-- Every nonempty selection of distinct, nonempty rows of the intersection
    matrix has odd sum on some nonempty column. -/
theorem odd_column (L : List (Mask A)) (ne : L ≠ []) (dis : L.Nodup)
    (pos : ∀ S ∈ L, ∃ i, S i) : ∃ T : Mask A, (∃ i, T i) ∧ hits T L % 2 = 1 := by
  obtain ⟨S,ms⟩ := List.exists_mem_of_ne_nil L ne
  by_cases odd : L.length % 2 = 1
  · obtain ⟨i,_⟩ := pos S ms
    have every (R : Mask A) (mr : R ∈ L) : hit R (fun _ => True) := by
      obtain ⟨j,hj⟩ := pos R mr
      exact ⟨j,hj,True.intro⟩
    exact ⟨fun _ => True,⟨i,True.intro⟩,by rw [hit_all _ _ every]; exact odd⟩
  obtain ⟨B,mb,_,minB⟩ := minimal L (fun R => R ∈ L) inc (fun _ _ i h => h)
    (fun _ _ _ ab bc i h => bc i (ab i h))
    (fun _ _ ab ba => funext fun i => propext ⟨ab i,ba i⟩) S ms
  let T : Mask A := fun i => ¬ B i
  have miss : ¬hit B T := by rintro ⟨i,b,t⟩; exact t b
  have other (R : Mask A) (mr : R ∈ L) (diff : R ≠ B) : hit R T := by
    apply Classical.byContradiction
    intro bad
    exact diff (minB R mr mr fun i h => Classical.byContradiction fun b => bad ⟨i,h,b⟩)
  have count := hit_all_but_one L T B dis mb miss other
  have oddT : hits T L % 2 = 1 := by omega
  refine ⟨T,?_,oddT⟩
  apply Classical.byContradiction
  intro empty
  have none (D : List (Mask A)) : hits T D = 0 := by
    induction D with
    | nil => rfl
    | cons R D ih =>
      have bad : ¬hit R T := by rintro ⟨i,_,t⟩; exact empty ⟨i,t⟩
      rw [hits,ite_eq_right bad,ih]
  rw [none] at oddT
  contradiction

#print axioms hit_all
#print axioms hit_all_but_one
#print axioms odd_column

end Audit166
