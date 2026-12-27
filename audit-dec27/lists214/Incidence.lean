import Std

namespace Audit214

/-- If X has maximum deficiency, removing X ∩ N(X) leaves an independent
    family with at least as large a deficiency. Here the two intersection
    sizes agree, and c counts neighbors of the independent remainder. -/
theorem independent (x y i c t : Nat)
    (split : x = i+t) (outside : c+t ≤ y) : (x : Int)-y ≤ (i : Int)-c := by
  omega

/-- Apply maximality to I ∪ T where T misses I.  c=|N(I)| and
    d=|N(T) \\ N(I)|. This gives the remaining Hall inequality. -/
theorem residual_hall (i t c d : Nat)
    (maximal : (i : Int)+t-(c+d) ≤ (i : Int)-c) : t ≤ d := by
  omega

/-- If each of two tests bans at most one value, three distinct values
    always suffice, even if the banned sets have a common element. -/
theorem extend {X : Type} (x y z : X) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (P Q : X → Prop) (p : ∀ a b, P a → P b → a = b) (q : ∀ a b, Q a → Q b → a = b) :
    ∃ a, (a = x ∨ a = y ∨ a = z) ∧ ¬P a ∧ ¬Q a := by
  by_cases hx : ¬P x ∧ ¬Q x
  · exact ⟨x,.inl rfl,hx⟩
  by_cases hy : ¬P y ∧ ¬Q y
  · exact ⟨y,.inr (.inl rfl),hy⟩
  exact ⟨z,.inr (.inr rfl),by grind⟩

/-- The number of remaining incidences after reserving the singleton rows.
    'extra' tracks the one possible second singleton at a variable. -/
theorem local_count (degree used extra : Nat)
    (bound : degree+used ≤ 3) (singles : used ≤ 1+extra) :
    degree ≤ 2*(2-used)+extra := by omega

def totalCapacity (l : List (Nat × Nat × Nat)) :=
  (l.map (fun r => 2-r.2.1)).sum

def totalDegree (l : List (Nat × Nat × Nat)) :=
  (l.map (fun r => r.1)).sum

def totalExtra (l : List (Nat × Nat × Nat)) :=
  (l.map (fun r => r.2.2)).sum

theorem incidence_count (l : List (Nat × Nat × Nat))
    (bounds : ∀ r ∈ l, r.1 + r.2.1 ≤ 3 ∧ r.2.1 ≤ 1+r.2.2) :
    totalDegree l ≤ 2*totalCapacity l+totalExtra l := by
  induction l with
  | nil => simp [totalCapacity, totalDegree, totalExtra]
  | cons r l ih =>
    have h := bounds r (List.mem_cons_self ..)
    have hs := local_count _ _ _ h.1 h.2
    have rest := ih fun r hr => bounds _ (List.mem_cons_of_mem _ hr)
    simp only [totalDegree, totalCapacity, totalExtra, List.map_cons, List.sum_cons] at *
    omega

theorem reserve_hall (l : List (Nat × Nat × Nat)) (rows : Nat)
    (bounds : ∀ r ∈ l, r.1 + r.2.1 ≤ 3 ∧ r.2.1 ≤ 1+r.2.2)
    (twice : 2*rows ≤ totalDegree l) (exception : totalExtra l ≤ 1) :
    rows ≤ totalCapacity l := by
  have h := incidence_count l bounds
  omega

/-- Two variables are linked if they occur together in an unchanged row. -/
inductive Reach {Var : Type} (join : Var → Var → Prop) (a : Var) : Var → Prop
  | start : Reach join a a
  | next {x y} : Reach join a x → join x y → Reach join a y

/-- Saturation propagates through unchanged rows and cannot reach
    a variable omitted from the new row. -/
theorem no_cross {Var Row : Type} (used : Var → Prop) (chosen : Row → Prop)
    (old : Row → Var → Prop) (e : Row) (a b : Var)
    (start : used a) (full : ∀ x, used x → ∀ r, old r x → chosen r)
    (unchanged : ∀ r, chosen r → r ≠ e → ∀ x, old r x → used x)
    (omitted : ¬used b) :
    ¬Reach (fun x y => ∃ r, r ≠ e ∧ old r x ∧ old r y) a b := by
  intro path
  apply omitted
  clear omitted
  induction path with
  | start => exact start
  | next _ edge ih =>
    obtain ⟨r,ne,left,right⟩ := edge
    exact unchanged r (full _ ih _ left) ne _ right

/-- A nonempty union of components after deleting vertex e. -/
def Branch {Node : Type} (adj : Node → Node → Prop) (e : Node) (D : List Node) : Prop :=
  D ≠ [] ∧ e ∉ D ∧ ∀ x ∈ D, ∀ y, adj x y → y ≠ e → y ∈ D

/-- Minimize over nonempty unions of components at inner cuts.
    A further inner cut in D would have a branch away from e with
    a neighbor of that cut. Its intersection with D is strictly smaller. -/
theorem endmost {Node : Type} (adj : Node → Node → Prop) (inner : Node → Prop)
    (e : Node) (D : List Node) (nd : D.Nodup) (br : Branch adj e D)
    (minimum : ∀ f, inner f → ∀ C, C.Nodup → Branch adj f C → D.length ≤ C.length)
    (separated : ∀ f ∈ D, inner f → ∃ C, Branch adj f C ∧ e ∉ C ∧ ∃ x ∈ C, adj f x) :
    ∀ f ∈ D, ¬ inner f := by
  classical
  intro f hf h
  obtain ⟨C, b, miss, x, hx, hfx⟩ := separated f hf h
  let U := D.filter (fun z => decide (z ∈ C))
  have mem (z : Node) : z ∈ U ↔ z ∈ D ∧ z ∈ C := by simp [U]
  have xD := br.2.2 f hf x hfx (fun eq => miss (eq ▸ hx))
  have fU : f ∉ U := fun memf => b.2.1 ((mem f).mp memf).2
  have sub : Branch adj f U := by
    refine ⟨List.ne_nil_of_mem ((mem x).mpr ⟨xD,hx⟩), fU, ?_⟩
    intro z hz y zy yf
    obtain ⟨zd,zc⟩ := (mem z).mp hz
    have yc := b.2.2 z zc y zy yf
    exact (mem y).mpr ⟨br.2.2 z zd y zy (fun eq => miss (eq ▸ yc)), yc⟩
  have nu : U.Nodup := nd.filter _
  have longer := minimum f h U nu sub
  have distinct : (f :: U).Nodup := List.nodup_cons.mpr ⟨fU, nu⟩
  have subset : f :: U ⊆ D := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | m
    · exact hf
    · exact ((mem z).mp m).1
  have bound := distinct.length_le_of_subset subset
  rw [List.length_cons] at bound
  omega

#print axioms endmost
#print axioms independent
#print axioms residual_hall
#print axioms extend
#print axioms local_count
#print axioms incidence_count
#print axioms reserve_hall
#print axioms no_cross
end Audit214
