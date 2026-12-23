import FreshRows

/-!
# One fresh row and its possible outer addresses

An adaptive transcript logs some bits of an unknown t-bit row. It can
also ask outer questions indexed by t-bit strings. The combined count
is at most t. Keeping all recorded row bits unchanged preserves the
outer question list. Under these hypotheses at most half the rows can
appear in their own list of outer questions.
-/

namespace PaperCircuit.Maximum
open FiniteUnion
variable {t : Nat}

def changed (a : Bits t) (i : Fin t) : Bits t :=
  fun j => if j = i then !(a i) else a j

theorem undo_change (a : Bits t) (i : Fin t) : changed (changed a i) i = a := by
  funext j
  by_cases eq : j = i <;> simp [changed,eq]

def cylinder (K : List (Bits t)) (a : Bits t) (is : List (Fin t)) :=
  K.filter fun b => is.all fun i => decide (b i = a i)

theorem in_cylinder (K : List (Bits t)) (all : ∀ a, a ∈ K) (a b : Bits t) (is : List (Fin t)) :
    b ∈ cylinder K a is ↔ ∀ i ∈ is, b i = a i := by
  simp [cylinder,all,List.all_eq_true]

/-- Fixing one additional coordinate leaves at least half the assignments
in a cylinder. A repeated coordinate only makes the inequality looser. -/
theorem halve (K : List (Bits t)) (nd : K.Nodup) (all : ∀ a, a ∈ K)
    (a : Bits t) (is : List (Fin t)) (i : Fin t) :
    (cylinder K a is).length ≤ 2 * (cylinder K a (i::is)).length := by
  let Y := cylinder K a (i::is)
  have sub : cylinder K a is ⊆ Y ++ Y.map (fun b => changed b i) := by
    intro b hb
    have tail := (in_cylinder K all a b is).mp hb
    by_cases eq : b i = a i
    · apply List.mem_append_left
      exact (in_cylinder K all a b _).mpr (fun j hj =>
        (List.mem_cons.mp hj).elim (fun same => same ▸ eq) (tail j))
    · apply List.mem_append_right
      refine List.mem_map.mpr ⟨changed b i, ?_, undo_change b i⟩
      apply (in_cylinder K all a _ _).mpr
      intro j hj
      rcases List.mem_cons.mp hj with rfl | more
      · have e : (!(b j)) = a j := by cases h : b j <;> cases k : a j <;> simp_all
        simpa [changed] using e
      · have diff : j ≠ i := fun same => eq (same ▸ tail j more)
        simpa [changed,diff] using tail j more
  have nd' : (cylinder K a is).Nodup := List.Pairwise.filter _ nd
  have h := nd'.length_le_of_subset sub
  rw [List.length_append,List.length_map,← Nat.two_mul] at h
  exact h

theorem cylinder_count (K : List (Bits t)) (nd : K.Nodup) (all : ∀ a, a ∈ K)
    (a : Bits t) (is : List (Fin t)) :
    K.length ≤ 2^is.length * (cylinder K a is).length := by
  induction is with
  | nil =>
    have same : cylinder K a [] = K := List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [same]
    simp
  | cons i is ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ (halve K nd all a is i))

theorem twice (n : Nat) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n => rw [Nat.pow_succ]; omega

open Classical in
noncomputable def fiber (K : List (Bits t)) (f : Bits t → List (Bits t)) (u : List (Bits t)) :=
  K.filter fun z => decide (f z = u)

theorem fiber_count (K : List (Bits t)) (nd : K.Nodup) (all : ∀ a, a ∈ K)
    (size : K.length = 2^t) (seen : Bits t → List (Fin t)) (f : Bits t → List (Bits t))
    (short : ∀ a, (seen a).length + (f a).length ≤ t)
    (stable : ∀ a b, (∀ i ∈ seen a, b i = a i) → f b = f a) (a : Bits t) :
    2*(f a).length ≤ (fiber K f (f a)).length := by
  classical
  have sub : cylinder K a (seen a) ⊆ fiber K f (f a) := by
    intro b hb
    exact List.mem_filter.mpr ⟨all _,decide_eq_true (stable a b ((in_cylinder K all _ _ _).mp hb))⟩
  have nd' : (cylinder K a (seen a)).Nodup := List.Pairwise.filter _ nd
  have first := cylinder_count K nd all a (seen a)
  rw [size] at first
  apply Nat.le_trans _ (nd'.length_le_of_subset sub)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (seen a).length)
  apply Nat.le_trans _ first
  apply Nat.le_trans (Nat.mul_le_mul_left _ (twice (f a).length))
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (short a)

#print axioms cylinder_count
#print axioms fiber_count
end PaperCircuit.Maximum

/-!
# Charge two slots in each fiber for every successful outer guess

The lookup uses the position of the real row in its own outer trace. A
second bit distinguishes two unused slots per such row. Slots serve as
indices into the list of assignments producing the same outer trace.
-/
namespace PaperCircuit.Maximum
open FiniteUnion Classical
variable {t : Nat}

private theorem pair_bound {α : Type} (D K : List α) (nd : D.Nodup)
    (all : ∀ a, a ∈ K) (f : α → Bool → α)
    (inj : ∀ a ∈ D, ∀ b ∈ D, ∀ u v, f a u = f b v → a = b ∧ u = v) :
    2*D.length ≤ K.length := by
  let cells (u : Bool) := D.map (fun a => f a u)
  have each (u : Bool) : (cells u).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ nd)
    exact fun ha hb ne eq => ne (inj _ ha _ hb _ _ eq).1
  have both : (cells false ++ cells true).Nodup := by
    refine List.nodup_append.mpr ⟨each _,each _, ?_⟩
    intro a ha b hb eq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact Bool.false_ne_true (inj x hx y hy false true eq).2
  have bound := both.length_le_of_subset (l₂ := K) (fun {_} _ => all _)
  simp only [cells, List.length_append, List.length_map] at bound
  omega

private theorem index_injective {α : Type} [BEq α] [LawfulBEq α] (u : List α)
    {a b : α} (ha : a ∈ u) (hb : b ∈ u) (same : u.idxOf a = u.idxOf b) : a = b := by
  have left := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
  have right := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
  have eq := congrArg (fun i => u[i]?) same
  simp only [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ha),
    List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hb),left,right,Option.some.injEq] at eq
  exact eq

/-- At most half of the possible fresh rows have their true outer address
among the questions asked on the selected input. -/
theorem hit_half (K : List (Bits t)) (nd : K.Nodup) (all : ∀ a, a ∈ K)
    (size : K.length = 2^t) (seen : Bits t → List (Fin t)) (f : Bits t → List (Bits t))
    (short : ∀ a, (seen a).length + (f a).length ≤ t)
    (stable : ∀ a b, (∀ i ∈ seen a, b i = a i) → f b = f a) :
    2*(K.filter (fun y => decide (y ∈ f y))).length ≤ K.length := by
  let bucket := fiber K f
  let lookup (u : List (Bits t)) (i : Nat) := (bucket u)[i]?.getD (fun _ => false)
  have trace (u : List (Bits t)) (i : Nat) (hi : i < (bucket u).length) :
      f (lookup u i) = u := by
    unfold lookup
    rw [List.getElem?_eq_getElem hi]
    have mem : (bucket u)[i] ∈ bucket u := List.getElem_mem _
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  have unique (u : List (Bits t)) (i j : Nat) (hi : i < (bucket u).length)
      (hj : j < (bucket u).length) (eq : lookup u i = lookup u j) : i = j := by
    unfold lookup at eq
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at eq
    have fresh : (bucket u).Nodup := List.Pairwise.filter _ nd
    exact (List.Nodup.getElem_inj fresh).mp eq
  let slot (a : Bits t) (v : Bool) := 2*(f a).idxOf a + v.toNat
  have fit (a : Bits t) (ha : a ∈ f a) (v : Bool) : slot a v < (bucket (f a)).length := by
    have rank := List.idxOf_lt_length_iff.mpr ha
    have ample := fiber_count K nd all size seen f short stable a
    unfold slot bucket
    cases v <;> simp [Bool.toNat] <;> omega
  apply pair_bound _ K (List.Pairwise.filter _ nd) all (fun a v => lookup (f a) (slot a v))
  intro a ha b hb u v eq
  have ita : a ∈ f a := of_decide_eq_true (List.mem_filter.mp ha).2
  have itb : b ∈ f b := of_decide_eq_true (List.mem_filter.mp hb).2
  have ia := fit a ita u
  have ib := fit b itb v
  have key := (trace (f a) _ ia).symm.trans ((congrArg f eq).trans (trace (f b) _ ib))
  rw [key] at eq ia
  have ix := unique (f b) _ _ ia ib eq
  unfold slot at ix
  rw [key] at ix ita
  have rank : (f b).idxOf a = (f b).idxOf b := by
    cases u <;> cases v <;> simp [Bool.toNat] at ix <;> omega
  refine ⟨index_injective _ ita itb rank, ?_⟩
  cases u <;> cases v <;> simp [Bool.toNat] at ix ⊢ <;> omega

#print axioms hit_half
end PaperCircuit.Maximum

/-!
# Reading and resampling a finite oracle

A prefix of length 2^(max(s,T)+1)-1 contains every answer needed for the
target, and every answer a charged circuit under budget T may inspect.
Targets are disjoint from the table of inner replies. Resampling an inner
row cannot change the outer function. Flipping an outer bit cannot change
an inner row.
-/

namespace PaperCircuit.Maximum
open FiniteUnion ProbeBound
variable {n R t s T : Nat}

abbrev State (s T : Nat) := Bits (depth s T)

namespace Batch
variable (B : Batch n R t s T)

def slot (z : Site R t) : Fin (depth s T) :=
  ⟨shortlex (B.inner z),shortlex_lt _ (by rw [B.inner_width]; exact Nat.le_max_left _ _)⟩

def outputSlot (y : Bits t) : Fin (depth s T) :=
  ⟨shortlex (B.outer y),shortlex_lt _ (by rw [B.outer_width]; exact Nat.le_max_left _ _)⟩

theorem slot_inj : Function.Injective B.slot :=
  fun _ _ eq => B.inner_inj (shortlex_injective (congrArg Fin.val eq))

theorem lookup (a : State s T) (z : Site R t) :
    fromBits a (B.inner z) = grid B.slot a z := by
  have hi : shortlex (B.inner z) < depth s T := (B.slot z).isLt
  simp only [fromBits,hi,dite_true]
  rfl

def row (a : State s T) (r : Fin R) : Bits t := fun j => fromBits a (B.inner (r,j))

noncomputable def setRow (a : State s T) (r : Fin R) (y : Bits t) : State s T :=
  write B.slot a (Amplify.replace (grid B.slot a) r y)

theorem set_cell (a : State s T) (r : Fin R) (y : Bits t) (z : Site R t) :
    fromBits (B.setRow a r y) (B.inner z) =
      if z.1 = r then y z.2 else fromBits a (B.inner z) := by
  rw [B.lookup,B.lookup,setRow,grid_write _ B.slot_inj]
  rfl

theorem read_set (a : State s T) (r : Fin R) (y : Bits t) :
    B.row (B.setRow a r y) r = y := by
  funext j
  simp [row, set_cell]

theorem read_other (a : State s T) (r : Fin R) (y : Bits t) (u : Fin R) (ne : u ≠ r) :
    B.row (B.setRow a r y) u = B.row a u := by
  funext j
  simp [row, set_cell, ne]

theorem set_undo (a : State s T) (r : Fin R) (y : Bits t) :
    B.setRow (B.setRow a r y) r (B.row a r) = a := by
  apply FiniteUnion.restore B.slot
  · rw [setRow, mask_write,setRow,mask_write]
  · rw [setRow, grid_write _ B.slot_inj,setRow,grid_write _ B.slot_inj]
    funext z
    rcases z with ⟨u,j⟩
    by_cases e : u = r
    · subst u
      simp [Amplify.replace,row,B.lookup]
    · simp [Amplify.replace,e]

theorem untouched (a : State s T) (r : Fin R) (y : Bits t) (q : List Bool)
    (off : ∀ j, B.inner (r,j) ≠ q) :
    fromBits (B.setRow a r y) q = fromBits a q := by
  by_cases inside : ∃ z, B.inner z = q
  · obtain ⟨⟨u,j⟩,rfl⟩ := inside
    have ne : u ≠ r := fun e => off j (by rw [e])
    simp [B.set_cell,ne]
  · unfold fromBits
    split
    · rename_i hi
      have not_slot : ∀ z, B.slot z ≠ ⟨shortlex q,hi⟩ :=
        fun z eq => inside ⟨z,shortlex_injective (congrArg Fin.val eq)⟩
      rw [← mask_away B.slot (B.setRow a r y) _ not_slot, ← mask_away B.slot a _ not_slot,setRow,mask_write]
    · rfl

def flip (a : State s T) (y : Bits t) : State s T := changed a (B.outputSlot y)

theorem flip_twice (a : State s T) (y : Bits t) : B.flip (B.flip a y) y = a :=
  undo_change _ _

theorem flip_at (a : State s T) (y : Bits t) :
    fromBits (B.flip a y) (B.outer y) = !(fromBits a (B.outer y)) := by
  have hi : shortlex (B.outer y) < depth s T := (B.outputSlot y).isLt
  simp [flip,changed,fromBits,hi,outputSlot]

theorem flip_off (a : State s T) (y : Bits t) (q : List Bool) (ne : q ≠ B.outer y) :
    fromBits (B.flip a y) q = fromBits a q := by
  unfold fromBits
  split
  · rename_i hi
    have diff : (⟨shortlex q,hi⟩ : Fin _) ≠ B.outputSlot y :=
      fun eq => ne (shortlex_injective (congrArg Fin.val eq))
    simp [flip,changed,diff]
  · rfl

theorem flip_row (a : State s T) (y : Bits t) (u : Fin R) : B.row (B.flip a y) u = B.row a u :=
  funext fun j => B.flip_off a y _ (B.disjoint (u,j) y)

theorem target_set (a : State s T) (r : Fin R) (y : Bits t) (u : Fin R) (ne : u ≠ r) :
    target B (fromBits (B.setRow a r y)) u = target B (fromBits a) u := by
  change fromBits (B.setRow a r y) (B.outer (B.row (B.setRow a r y) u)) = _
  rw [B.read_other a r y u ne,B.untouched a r y _ (fun j => B.disjoint (r,j) _)]
  rfl

open Classical in
theorem target_flip (a : State s T) (r : Fin R) (y : Bits t) :
    target B (fromBits (B.flip a y)) r =
      if B.row a r = y then !(target B (fromBits a) r) else target B (fromBits a) r := by
  change fromBits (B.flip a y) (B.outer (B.row (B.flip a y) r)) = _
  rw [B.flip_row]
  split
  · rename_i eq
    rw [← eq,B.flip_at]
    rfl
  · rename_i ne
    exact B.flip_off a y _ (fun eq => ne (B.outer_inj eq))

end Batch

#print axioms Batch.set_undo
#print axioms Batch.target_flip
end PaperCircuit.Maximum

/-! Decode which queries read the inner table and which reach the
outer function. The decoding is used only to bound the finite count. -/
namespace PaperCircuit.Maximum
open FiniteUnion ProbeBound
variable {n R t s T : Nat}

open Classical in
noncomputable def inverse {α : Type} (f : α → List Bool) (q : List Bool) : Option α :=
  if h : ∃ x, f x = q then some (Classical.choose h) else none

theorem inverse_eq {α : Type} (f : α → List Bool) (q : List Bool) (x : α)
    (eq : inverse f q = some x) : f x = q := by
  unfold inverse at eq
  split at eq
  · rename_i h
    rw [← Option.some.inj eq]
    exact Classical.choose_spec h
  · contradiction

theorem inverse_at {α : Type} (f : α → List Bool) (inj : Function.Injective f) (x : α) :
    inverse f (f x) = some x := by
  have h : ∃ z, f z = f x := ⟨x,rfl⟩
  rw [inverse,dite_eq_left h]
  exact congrArg some (inj (Classical.choose_spec h))

theorem decoded {α : Type} (f : α → List Bool) (inj : Function.Injective f)
    (qs : List (List Bool)) (x : α) :
    x ∈ qs.filterMap (inverse f) ↔ f x ∈ qs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨q,hq,eq⟩
    rw [inverse_eq f q x eq]
    exact hq
  · exact fun h => ⟨_,h,inverse_at f inj x⟩

namespace Batch
variable (B : Batch n R t s T)

def asks (d : Circuit (n+2)) (r : Fin R) (a : State s T) :=
  Exact.questions s (fromBits a) d (input (B.rows r))

noncomputable def innerLog (d : Circuit (n+2)) (r : Fin R) (a : State s T) :=
  (B.asks d r a).filterMap (inverse B.inner)

noncomputable def outerLog (d : Circuit (n+2)) (r : Fin R) (a : State s T) :=
  (B.asks d r a).filterMap (inverse B.outer)

noncomputable def innerRows (d : Circuit (n+2)) (r : Fin R) (a : State s T) :=
  (B.innerLog d r a).map Prod.fst

noncomputable def seen (d : Circuit (n+2)) (r : Fin R) (a : State s T) :=
  (B.innerLog d r a).filterMap fun z => if z.1 = r then some z.2 else none

theorem has_cell (d : Circuit (n+2)) (r : Fin R) (a : State s T) (z : Site R t) :
    z ∈ B.innerLog d r a ↔ B.inner z ∈ B.asks d r a :=
  decoded B.inner B.inner_inj _ _

theorem has_outer (d : Circuit (n+2)) (r : Fin R) (a : State s T) (y : Bits t) :
    y ∈ B.outerLog d r a ↔ B.outer y ∈ B.asks d r a :=
  decoded B.outer B.outer_inj _ _

theorem has_seen (d : Circuit (n+2)) (r : Fin R) (a : State s T) (j : Fin t)
    (h : B.inner (r,j) ∈ B.asks d r a) : j ∈ B.seen d r a :=
  List.mem_filterMap.mpr ⟨(r,j),(B.has_cell d r a _).mpr h, by simp⟩

theorem disjoint_count (qs : List (List Bool)) :
    (qs.filterMap (inverse B.inner)).length + (qs.filterMap (inverse B.outer)).length ≤ qs.length := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    rw [List.filterMap_cons,List.filterMap_cons,List.length_cons]
    cases e : inverse B.inner q <;> cases h : inverse B.outer q <;>
      simp only [List.length_cons] <;> try omega
    rename_i z y
    exact False.elim (B.disjoint z y ((inverse_eq B.inner q z e).trans (inverse_eq B.outer q y h).symm))

theorem short (d : Small n T) (budget : T < (s+1)*(t+1)) (r : Fin R) (a : State s T) :
    (B.innerLog d.val r a).length + (B.outerLog d.val r a).length ≤ t := by
  apply Nat.le_trans (B.disjoint_count (B.asks d.val r a))
  rw [asks,Exact.question_length]
  have less := Nat.lt_of_le_of_lt d.property budget
  rw [Exact.decompose d.val s] at less
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) less))

theorem seen_short (d : Small n T) (budget : T < (s+1)*(t+1)) (r : Fin R) (a : State s T) :
    (B.seen d.val r a).length + (B.outerLog d.val r a).length ≤ t := by
  exact Nat.le_trans (Nat.add_le_add_right (List.length_filterMap_le _ _) _) (B.short d budget r a)

theorem vary (d : Circuit (n+2)) (r : Fin R) (a : State s T) (x y : Bits t)
    (agree : ∀ j ∈ B.seen d r (B.setRow a r x), y j = x j) :
    B.outerLog d r (B.setRow a r y) = B.outerLog d r (B.setRow a r x) := by
  have no (q : List Bool) (off : ∀ j, B.inner (r,j) ≠ q) :
      fromBits (B.setRow a r x) q = fromBits (B.setRow a r y) q :=
    (B.untouched a r x q off).trans (B.untouched a r y q off).symm
  have narrow (q : List Bool) (other : q.length ≠ s) :
      fromBits (B.setRow a r x) q = fromBits (B.setRow a r y) q :=
    no q (fun j eq => other (eq ▸ B.inner_width (r,j)))
  have same (q : List Bool) (mem : q ∈ B.asks d r (B.setRow a r x)) :
      fromBits (B.setRow a r x) q = fromBits (B.setRow a r y) q := by
    by_cases hit : ∃ j, B.inner (r,j) = q
    · obtain ⟨j,rfl⟩ := hit
      have eq := agree j (B.has_seen d r _ j mem)
      simp [B.set_cell,eq]
    · exact no q (fun j eq => hit ⟨j,eq⟩)
  have tr := (Exact.same_run d _ _ (input (B.rows r)) narrow same).1
  unfold outerLog asks
  rw [tr]

end Batch
#print axioms Batch.vary
#print axioms Batch.short
end PaperCircuit.Maximum

/-!
# Apply the fresh-row and outer-bit counting argument to charged circuits

Changing an untouched inner row preserves every earlier record. Changing
an unexposed outer bit preserves every earlier test and reverses the result
of a test whose target is that bit.
-/

namespace PaperCircuit.Maximum
open FiniteUnion ProbeBound
variable {n R t s T : Nat}

namespace Batch
variable (B : Batch n R t s T)

def win (d : Circuit (n+2)) (r : Fin R) (a : State s T) : Bool :=
  decide (d.outputs B.rows (fromBits a) r = target B (fromBits a) r)

theorem stable_row (d : Circuit (n+2)) (a : State s T) (r u : Fin R) (x : Bits t)
    (ne : u ≠ r) (miss : r ∉ B.innerRows d u a) :
    B.innerRows d u (B.setRow a r x) = B.innerRows d u a ∧
    B.outerLog d u (B.setRow a r x) = B.outerLog d u a ∧
    B.row (B.setRow a r x) u = B.row a u ∧ B.win d u (B.setRow a r x) = B.win d u a := by
  have away (q : List Bool) (off : q.length ≠ s) :
      fromBits a q = fromBits (B.setRow a r x) q :=
    (B.untouched a r x q (fun j eq => off (eq ▸ B.inner_width (r,j)))).symm
  have queried (q : List Bool) (h : q ∈ B.asks d u a) :
      fromBits a q = fromBits (B.setRow a r x) q := by
    apply Eq.symm
    apply B.untouched
    intro j eq
    apply miss
    exact List.mem_map.mpr ⟨(r,j),(B.has_cell d u a _).mpr (eq.symm ▸ h),rfl⟩
  obtain ⟨tr,out⟩ := Exact.same_run d _ _ (input (B.rows u)) away queried
  change B.asks d u a = B.asks d u (B.setRow a r x) at tr
  change d.outputs B.rows (fromBits a) u = d.outputs B.rows (fromBits (B.setRow a r x)) u at out
  refine ⟨?_,?_,B.read_other a r x u ne,?_⟩
  · rw [innerRows,innerRows,innerLog,innerLog,tr]
  · rw [outerLog,outerLog,tr]
  · rw [win,win,B.target_set a r x u ne,out]

open Classical in
theorem stable_flip (d : Circuit (n+2)) (a : State s T) (r : Fin R) (y : Bits t)
    (miss : y ∉ B.outerLog d r a) :
    B.innerRows d r (B.flip a y) = B.innerRows d r a ∧
    B.outerLog d r (B.flip a y) = B.outerLog d r a ∧
    B.row (B.flip a y) r = B.row a r ∧
    B.win d r (B.flip a y) = (if B.row a r = y then !(B.win d r a) else B.win d r a) := by
  have away (q : List Bool) (off : q.length ≠ s) :
      fromBits a q = fromBits (B.flip a y) q :=
    (B.flip_off a y q (fun eq => off (eq.symm ▸ B.outer_width y))).symm
  have queried (q : List Bool) (h : q ∈ B.asks d r a) :
      fromBits a q = fromBits (B.flip a y) q := by
    apply Eq.symm
    apply B.flip_off
    intro eq
    exact miss ((B.has_outer d r a y).mpr (eq ▸ h))
  obtain ⟨tr,out⟩ := Exact.same_run d _ _ (input (B.rows r)) away queried
  change B.asks d r a = B.asks d r (B.flip a y) at tr
  change d.outputs B.rows (fromBits a) r = d.outputs B.rows (fromBits (B.flip a y)) r at out
  refine ⟨?_,?_,B.flip_row a y r,?_⟩
  · rw [innerRows,innerRows,innerLog,innerLog,tr]
  · rw [outerLog,outerLog,tr]
  · rw [win,win,B.target_flip,← out]
    split
    · cases d.outputs B.rows (fromBits a) r <;> cases target B (fromBits a) r <;> decide
    · rfl

noncomputable def experiment (d : Small n T) (budget : T < (s+1)*(t+1)) :
    _root_.Maximum.Experiment (State s T) R t where
  inner := B.innerRows d.val
  outer := B.outerLog d.val
  row := B.row
  win := B.win d.val
  set := B.setRow
  flip := B.flip
  shortRows r a := by
    rw [innerRows, List.length_map]
    exact Nat.le_trans (Nat.le_add_right _ _) (B.short d budget r a)
  shortF r a := Nat.le_trans (Nat.le_add_left _ _) (B.short d budget r a)
  read_set := B.read_set
  undo := B.set_undo
  twice := B.flip_twice
  stable_row := B.stable_row d.val
  stable_flip := B.stable_flip d.val

/-- A circuit has t wide-query opportunities per input, counting inner and
outer probes jointly. -/
theorem bound (d : Small n T) (budget : T < (s+1)*(t+1)) (c : Nat)
    (room : 6*(c+n)*(t+1) ≤ R) (fresh : 4*(6*(c+n)*(t+1)) ≤ 2^t) :
    2^(c+n)*((Exact.vectors (depth s T)).filter (fun a =>
      (List.finRange R).all (fun r => B.win d.val r a))).length ≤
      (Exact.vectors (depth s T)).length := by
  let E := B.experiment d budget
  apply _root_.Maximum.Experiment.rescale
  apply E.amplify _ (Exact.vectors t) (Exact.vectors_nodup _) (Exact.vectors_nodup _)
    Exact.vectors_all Exact.vectors_all _ _ room (by rwa [Exact.vectors_length])
  intro a r
  exact hit_half _ (Exact.vectors_nodup t) Exact.vectors_all (Exact.vectors_length t)
    (fun y => B.seen d.val r (B.setRow a r y))
    (fun y => B.outerLog d.val r (B.setRow a r y))
    (fun y => B.seen_short d budget r (B.setRow a r y))
    (fun x y => B.vary d.val r a x y)

end Batch
#print axioms Batch.stable_row
#print axioms Batch.stable_flip
#print axioms Batch.bound
end PaperCircuit.Maximum
