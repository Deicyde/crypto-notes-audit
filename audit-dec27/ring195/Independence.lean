import Std

/-!
A check of the coefficient argument for a vertex added to a cover.
The hypotheses below start after comparing coefficients and cancelling
the nonzero interpolation weights. No characteristic restriction or
division by a component size is needed.
-/
namespace Audit195.Independence

variable {V F I : Type}

/-- Every member of a finite set has a preimage in it.
Then no member can be mapped out of it. -/
theorem closed (s : List V) (distinct : s.Nodup) (f : V → V)
    (pre : ∀ y ∈ s, ∃ x ∈ s, f x = y) (x : V) (hx : x ∈ s) : f x ∈ s := by
  apply Classical.byContradiction
  intro no
  have extra : (f x :: s).Nodup := List.nodup_cons.mpr ⟨no,distinct⟩
  have small : f x :: s ⊆ s.map f := by
    intro y hy
    apply List.mem_map.mpr
    rcases List.mem_cons.mp hy with eq | mem
    · exact ⟨x,hx,eq.symm⟩
    · exact pre y mem
  have bad := extra.length_le_of_subset small
  simp only [List.length_cons, List.length_map] at bad
  omega

/-- One of the selected outgoing arrows decreases the distance
from each nonroot to a root. Thus no nonempty support is closed. -/
theorem descent (s : List V) (distinct : s.Nodup) (f : I → V → V) (depth : V → Nat)
    (pre : ∀ i y, y ∈ s → ∃ x ∈ s, f i x = y)
    (step : ∀ x ∈ s, ∃ i, depth (f i x) < depth x) (v : V) : v ∉ s := by
  suffices aux : ∀ d, ∀ x ∈ s, depth x < d → False from
    fun mem => aux (depth v + 1) v mem (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => intro x _ lt; omega
  | succ d ih =>
    intro x hx lt
    obtain ⟨i,less⟩ := step x hx
    exact ih (f i x) (closed s distinct (f i) (pre i) x hx) (by omega)

/-- The sum over the arrows ending at y. -/
def incoming [DecidableEq V] (add : F → F → F) (zero : F) (w : V → F)
    (f : V → V) (y : V) (vertices : List V) : F :=
  vertices.foldr (fun x total => if f x = y then add (w x) total else total) zero

theorem no_source [DecidableEq V] (add : F → F → F) (zero : F) (neutral : add zero zero = zero)
    (w : V → F) (f : V → V) (y : V) (vertices : List V)
    (none : ∀ x ∈ vertices, f x = y → w x = zero) :
    incoming add zero w f y vertices = zero := by
  induction vertices with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih fun u hu => none u (List.mem_cons.mpr (.inr hu))
    change (if f x = y then add (w x) (incoming add zero w f y xs)
      else incoming add zero w f y xs) = zero
    rw [rest]
    split
    next eq => rw [none x (by simp) eq, neutral]
    next => rfl

/-- If the coefficient at each vertex equals the sum of its
predecessors' coefficients, simultaneously for every arrow label,
and coefficients are zero on the roots, the relation is trivial. -/
theorem independent [DecidableEq V] (vertices : List V) (distinct : vertices.Nodup)
    (all : ∀ x, x ∈ vertices) (add : F → F → F) (zero : F) (neutral : add zero zero = zero)
    (f : I → V → V) (depth : V → Nat)
    (step : ∀ x, depth x ≠ 0 → ∃ i, depth (f i x) < depth x)
    (w : V → F) (roots : ∀ x, depth x = 0 → w x = zero)
    (eq : ∀ i y, w y = incoming add zero w (f i) y vertices) :
    ∀ x, w x = zero := by
  classical
  let s := vertices.filter fun x => decide (w x ≠ zero)
  have mem (x) : x ∈ s ↔ w x ≠ zero := by simp [s, all x]
  have pre (i : I) (y : V) (hy : y ∈ s) : ∃ x ∈ s, f i x = y := by
    apply Classical.byContradiction
    intro no
    apply (mem y).mp hy
    refine (eq i y).trans (no_source add zero neutral w (f i) y vertices ?_)
    intro x _ hx
    apply Classical.byContradiction
    exact fun nz => no ⟨x, (mem x).mpr nz, hx⟩
  have down (x : V) (hx : x ∈ s) := step x fun e => (mem x).mp hx (roots x e)
  intro x
  have no := descent s (distinct.sublist List.filter_sublist) f depth pre down x
  exact Classical.byContradiction fun nz => no ((mem x).mpr nz)

#print axioms closed
#print axioms descent
#print axioms no_source
#print axioms independent
end Audit195.Independence
