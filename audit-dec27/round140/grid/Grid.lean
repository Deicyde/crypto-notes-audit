import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Upper

/-! A rectangular grid in the original product and parallel-tree model. -/
noncomputable section
namespace Grid140
open AaronsonAmbainis Finset Upper140
variable {A B w r : ℕ}

def fair : Law Bool where
  ex f := ∑ b : Bool, (1 / 2 : ℝ) * f b
  isAverage := by
    refine ⟨Bool,inferInstance,fun _ => 1 / 2,id,fun _ => (half_pos zero_lt_one).le,?_,fun _ => rfl⟩
    rw [Fintype.sum_bool,add_halves]

abbrev Cell (A B : ℕ) := Fin A × Fin B
abbrev Grid (A B : ℕ) := Cell A B → Bool

abbrev space (A B : ℕ) : ProductSpace where
  Coord := Cell A B
  Value _ := Bool
  marginal _ := fair

def Good (x : Grid A B) : Prop := ∀ i, ∃ j, x (i,j) = true

open Classical in
def left (A B : ℕ) (k : Bool) (x : Grid A B) : ℝ :=
  if k then 1 else if Good x then 1 else 0

def empty (i : Fin A) (x : Grid A B) : ℝ :=
  if ∃ j, x (i,j) = true then 0 else 1

def right (A B : ℕ) (k : Bool) (x : Grid A B) : ℝ :=
  if k then ∑ i, empty i x else 1

theorem left_iff (x : Grid A B) : left A B false x ≠ 0 ↔ Good x := by
  simp [left]

theorem right_iff (x : Grid A B) : right A B true x = 0 ↔ Good x := by
  have nn (i : Fin A) (_ : i ∈ (univ : Finset (Fin A))) : 0 ≤ empty i x := by
    unfold empty
    split <;> simp
  change (∑ i, empty i x) = 0 ↔ _
  rw [sum_eq_zero_iff_of_nonneg nn]
  simp [empty, Good]

theorem disjoint (A B : ℕ) : HaveDisjointSupports (Ω := space A B) (left A B) (right A B) := by
  intro k j lt x
  have ordered : ∀ i j : Bool, i < j → i = false ∧ j = true := by decide
  obtain ⟨rfl,rfl⟩ := ordered k j lt
  exact or_iff_not_imp_left.mpr fun h => (right_iff x).mpr ((left_iff x).mp h)

theorem certificates (A B : ℕ) (k : Bool) :
    SupportIsUnionOfSubcubes (Ω := space A B) A (left A B k) := by
  intro x hx
  cases k with
  | true => exact ⟨∅,by simp,fun _ _ => one_ne_zero⟩
  | false =>
    have good := (left_iff x).mp hx
    unfold Good at good
    choose j hj using good
    refine ⟨(univ : Finset (Fin A)).image (fun i => (i,j i)),card_image_le.trans (by simp),?_⟩
    intro y agree
    refine (left_iff y).mpr fun i => ⟨j i, ?_⟩
    exact (agree _ (mem_image_of_mem _ (mem_univ i))).trans (hj i)

theorem row_degree (i : Fin A) : DegreeAtMost (Ω := space A B) B (empty i) := by
  refine .reads (univ.image fun j : Fin B => (i,j)) (card_image_le.trans (by simp)) ?_
  intro x y same
  have h : (∃ j, x (i,j) = true) ↔ (∃ j, y (i,j) = true) := by
    refine exists_congr fun j => ?_
    have e : x (i,j) = y (i,j) := same _ (mem_image_of_mem (fun j => (i,j)) (mem_univ j))
    rw [e]
  unfold empty
  exact if_congr h rfl rfl

theorem degree (A B : ℕ) (k : Bool) : DegreeAtMost (Ω := space A B) B (right A B k) := by
  cases k with
  | false => exact .reads ∅ (by simp) (fun _ _ _ => rfl)
  | true =>
    suffices ∀ S : Finset (Fin A), DegreeAtMost (Ω := space A B) B (fun x => ∑ i ∈ S, empty i x)
      from this univ
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty]; exact .reads ∅ (by simp) (fun _ _ _ => rfl)
    | insert i S hi ih =>
      simp only [sum_insert hi]
      exact .add (row_degree i) ih

/-- Among the cells read so far, a row has a one exactly when complete. -/
def Rule (P : Finset (Cell A B)) (x : Grid A B) : Prop :=
  ∀ i, (∀ j, (i,j) ∈ P) ↔ ∃ j, (i,j) ∈ P ∧ x (i,j) = true

/-- A batch can complete multiple rows at once. All old answers persist. -/
theorem extend {P : Finset (Cell A B)} {x : Grid A B} (ok : Rule P x) (Q : Finset (Cell A B)) :
    ∃ y, (∀ v ∈ P, y v = x v) ∧ Rule (P ∪ Q) y := by
  classical
  let y : Grid A B := fun v =>
    if v ∈ P then x v else decide (∀ j, (v.1,j) ∈ P ∪ Q)
  have old (v) (hv : v ∈ P) : y v = x v := by simp [y,hv]
  refine ⟨y,old,?_⟩
  intro i
  constructor
  · intro full
    by_cases h : ∀ j, (i,j) ∈ P
    · obtain ⟨j,hj,e⟩ := (ok i).mp h
      exact ⟨j,full j,(old (i,j) hj).trans e⟩
    · obtain ⟨j,hj⟩ := not_forall.mp h
      exact ⟨j,full j,by simpa [y,hj] using full⟩
  · rintro ⟨j,_,e⟩
    by_cases h : (i,j) ∈ P
    · rw [old _ h] at e
      exact fun l => mem_union_left _ ((ok i).mpr ⟨j,h,e⟩ l)
    · simpa [y,h] using e

/-- Reach a leaf following this rule, even when the tree asks for a bit
    a second time. The transcript is realized by a single total input. -/
theorem transcript (t : QueryTree (space A B) Bool)
    (P : Finset (Cell A B)) (x : Grid A B) (ok : Rule P x) :
    ∃ y : Grid A B, (∀ v ∈ P, y v = x v) ∧ Rule (P ∪ t.queried y) y := by
  induction t generalizing P x with
  | output k => exact ⟨x,fun _ _ => rfl,by simpa [QueryTree.queried] using ok⟩
  | read Q next ih =>
    obtain ⟨z,old,stable⟩ := extend ok Q
    obtain ⟨y,same,rule⟩ := ih (Q.restrict z) (P ∪ Q) z stable
    have e : Q.restrict y = Q.restrict z := funext fun i => same _ (mem_union_right _ i.prop)
    refine ⟨y,fun v hv => (same _ (mem_union_left _ hv)).trans (old v hv),?_⟩
    rw [QueryTree.queried,e,← union_assoc]
    exact rule

variable {t : QueryTree (space A B) Bool}

/-- The unseen cells can always be filled to give a one in every row.
    If a row were incomplete, filling them all with zero would give the
    opposite answer on the very same leaf. -/
theorem must_finish (sep : t.Separates (left A B) (right A B)) {x : Grid A B}
    (ok : Rule (t.queried x) x) : t.queried x = univ ∧ Good x := by
  let P : Finset (Cell A B) := t.queried x
  let fill (c : Bool) : Grid A B := fun v => if v ∈ P then x v else c
  have leaf (c : Bool) : fill c ∈ t.leaf x := fun v hv => ite_eq_left hv
  have yes : Good (fill true) := by
    intro i
    by_cases h : ∀ j, (i,j) ∈ P
    · obtain ⟨j,hj,e⟩ := (ok i).mp h
      exact ⟨j, (leaf true _ hj).trans e⟩
    · obtain ⟨j,hj⟩ := not_forall.mp h
      exact ⟨j,ite_eq_right hj⟩
  have ans := sep x false ⟨_,leaf true,(left_iff _).mpr yes⟩ ⟨_,leaf true,one_ne_zero⟩
  have full : Good (fill false) := by
    by_contra no
    have opp := sep x true ⟨_,leaf false,one_ne_zero⟩
      ⟨_,leaf false,mt (right_iff _).mp no⟩
    exact Bool.false_ne_true (ans.symm.trans opp)
  have complete (i : Fin A) : ∀ j, (i,j) ∈ P := by
    obtain ⟨j,e⟩ := full i
    by_cases hj : (i,j) ∈ P
    · exact (ok i).mpr ⟨j,hj,(leaf false _ hj).symm.trans e⟩
    · simp [fill,hj] at e
  refine ⟨eq_univ_of_forall fun v => complete v.1 v.2, fun i => ?_⟩
  obtain ⟨j,_,e⟩ := (ok i).mp (complete i)
  exact ⟨j,e⟩

theorem all_cells (hb : 0 < B) (sep : t.Separates (left A B) (right A B)) :
    ∃ x : Grid A B, t.queried x = univ ∧ Good x ∧ A * B ≤ t.queries x := by
  have : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  obtain ⟨x,_,ok⟩ := transcript t ∅ (fun _ => false) (by simp [Rule])
  rw [empty_union] at ok
  obtain ⟨full,yes⟩ := must_finish sep ok
  have count (s : QueryTree (space A B) Bool) : (s.queried x).card ≤ s.queries x := by
    induction s with
    | output => simp
    | read Q next ih => exact (card_union_le _ _).trans (Nat.add_le_add_left (ih _) _)
  refine ⟨x, full, yes, ?_⟩
  have h := count t
  rw [full, card_univ] at h
  simpa [space,Cell] using h

/-- The largest batch actually read on one path. -/
def peak {Ω : ProductSpace} : QueryTree Ω Bool → Ω → ℕ
  | .output _, _ => 0
  | .read Q next, x => max Q.card (peak (next (Q.restrict x)) x)

theorem path_cost {Ω : ProductSpace} (s : QueryTree Ω Bool) (x : Ω) :
    s.queries x ≤ s.rounds x * peak s x := by
  induction s with
  | output => simp
  | read Q next ih =>
    rw [QueryTree.queries,QueryTree.rounds,peak,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (le_max_left _ _)
      ((ih _).trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

/-- Width is forced on the very path querying the entire grid.
    Only the round bound on genuine input paths is used. -/
theorem peak_necessary (ha : 0 < A) (hb : 0 < B) (sep : t.Separates (left A B) (right A B))
    (few : ∀ x, t.rounds x ≤ min A B) :
    ∃ x, t.queried x = univ ∧ Good x ∧ A * B ≤ t.queries x ∧ max A B ≤ peak t x := by
  obtain ⟨x,full,yes,cost⟩ := all_cells hb sep
  refine ⟨x,full,yes,cost,?_⟩
  have h := (cost.trans (path_cost t x)).trans (Nat.mul_le_mul_right _ (few x))
  apply Nat.le_of_mul_le_mul_left _ (lt_min ha hb)
  rcases le_total A B with le | le
  · simpa [min_eq_left le,max_eq_right le] using h
  · simpa [min_eq_right le,max_eq_left le,Nat.mul_comm] using h

theorem width (sep : t.Separates (left A B) (right A B)) (size : Batches w r t) :
    A * B ≤ r * w := by
  rcases Nat.eq_zero_or_pos B with h | hb
  · simp [h]
  obtain ⟨x,-,-,cost⟩ := all_cells hb sep
  exact cost.trans (size.cost x).1

theorem optimal_width (ha : 0 < A) (hb : 0 < B)
    (sep : t.Separates (left A B) (right A B)) (size : Batches w (min A B) t) :
    max A B ≤ w := by
  have h := width sep size
  apply Nat.le_of_mul_le_mul_left _ (lt_min ha hb)
  rcases le_total A B with le | le
  · simpa [min_eq_left le,max_eq_right le] using h
  · simpa [min_eq_right le,max_eq_left le,Nat.mul_comm] using h

/-- The very same families have a tree attaining the worst-case bound. -/
theorem sharp (A B : ℕ) (hb : 0 < B) :
    ∃ s : QueryTree (space A B) Bool, s.Separates (left A B) (right A B) ∧
      Batches (max A B) (min A B) s ∧ (∀ x, s.queries x ≤ A * B) ∧
      ∃ x, s.queries x = A * B := by
  obtain ⟨s,sep,size,cost⟩ := minimum_rounds (Ω := space A B)
    (certificates A B) (degree A B) (disjoint A B)
  obtain ⟨x,-,-,lower⟩ := all_cells hb sep
  exact ⟨s,sep,size,fun y => (cost y).1,x,le_antisymm (cost x).1 lower⟩

end Grid140
#print axioms Grid140.fair
#print axioms Grid140.right_iff
#print axioms Grid140.certificates
#print axioms Grid140.degree
#print axioms Grid140.disjoint
#print axioms Grid140.extend
#print axioms Grid140.transcript
#print axioms Grid140.must_finish
#print axioms Grid140.all_cells
#print axioms Grid140.path_cost
#print axioms Grid140.peak_necessary
#print axioms Grid140.width
#print axioms Grid140.optimal_width
#print axioms Grid140.sharp
