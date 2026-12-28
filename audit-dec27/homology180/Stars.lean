import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Recovering vertices from the three-edge supports in a complete graph.
The support test is even incidence at each vertex. For a triangle with edges
a = uv, b = uw, c = vw, the star of u is exactly the edges meeting a and b
other than c. In particular, triangle triples cannot be interchanged with
star triples when n = 4. -/

namespace Homology180.Stars

open Finset
variable {n : ℕ}

abbrev Edge (n : ℕ) := {s : Finset (Fin n) // s.card = 2}
def edge (u v : Fin n) (ne : u ≠ v) : Edge n := ⟨{u, v}, card_pair ne⟩
def Meet (a b : Edge n) := ∃ u, u ∈ a.val ∧ u ∈ b.val

def Triangle (a b c : Edge n) : Prop :=
  ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ a.val = {u, v} ∧ b.val = {u, w} ∧ c.val = {v, w}

/-- For each vertex the third incidence bit is the xor of the first two. -/
def EvenTriple (a b c : Edge n) : Prop :=
  ∀ x, x ∈ c.val ↔ ((x ∈ a.val ∧ x ∉ b.val) ∨ (x ∈ b.val ∧ x ∉ a.val))

theorem has_endpoint (a : Edge n) : a.val.Nonempty := by
  rw [← card_pos, a.property]
  decide

theorem other {a : Edge n} {u : Fin n} (hu : u ∈ a.val) :
    ∃ v, u ≠ v ∧ a.val = {u, v} := by
  obtain ⟨x, y, ne, eq⟩ := card_eq_two.mp a.property
  rw [eq, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨_, ne, eq⟩
  · exact ⟨_, ne.symm, eq.trans (pair_comm _ _)⟩

theorem triangle_iff_even (a b c : Edge n) : Triangle a b c ↔ EvenTriple a b c := by
  constructor
  · rintro ⟨u, v, w, _, _, _, ha, hb, hc⟩ x
    simp only [hc, ha, hb, mem_insert, mem_singleton]
    grind
  · intro par
    have meet : Meet a b := by
      by_contra h
      have ac : a.val ⊆ c.val := fun x hx =>
        (par x).mpr (.inl ⟨hx, fun hy => h ⟨x, hx, hy⟩⟩)
      have bc : b.val ⊆ c.val := fun x hx =>
        (par x).mpr (.inr ⟨hx, fun hy => h ⟨x, hy, hx⟩⟩)
      have ab := (eq_of_subset_of_card_le ac (by rw [a.property, c.property])).trans
        (eq_of_subset_of_card_le bc (by rw [b.property, c.property])).symm
      obtain ⟨x, hx⟩ := has_endpoint a
      exact h ⟨x, hx, ab ▸ hx⟩
    obtain ⟨u, au, bu⟩ := meet
    obtain ⟨v, uv, ha⟩ := other au
    obtain ⟨w, uw, hb⟩ := other bu
    have vw : v ≠ w := by
      rintro rfl
      obtain ⟨x, hx⟩ := has_endpoint c
      have hh := (par x).mp hx
      rw [ha, hb] at hh
      grind
    refine ⟨u, v, w, uv, uw, vw, ha, hb, ?_⟩
    ext x
    simp only [par x, ha, hb, mem_insert, mem_singleton]
    grind

theorem meet_iff (a b : Edge n) : Meet a b ↔ a = b ∨ ∃ c, Triangle a b c := by
  constructor
  · rintro ⟨u, au, bu⟩
    obtain ⟨v, uv, ha⟩ := other au
    obtain ⟨w, uw, hb⟩ := other bu
    by_cases h : v = w
    · left
      exact Subtype.ext (by rw [ha, hb, h])
    · exact .inr ⟨edge v w h, u, v, w, uv, uw, h, ha, hb, rfl⟩
  · rintro (rfl | ⟨c, u, v, w, _, _, _, ha, hb, _⟩)
    · obtain ⟨u, hu⟩ := has_endpoint a
      exact ⟨u, hu, hu⟩
    · exact ⟨u, by simp [ha], by simp [hb]⟩

theorem star {a b c : Edge n} {u v w : Fin n}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (ha : a.val = {u, v}) (hb : b.val = {u, w}) (hc : c.val = {v, w}) (d : Edge n) :
    u ∈ d.val ↔ Meet d a ∧ Meet d b ∧ d ≠ c := by
  constructor
  · intro h
    refine ⟨⟨u, h, by simp [ha]⟩, ⟨u, h, by simp [hb]⟩, ?_⟩
    rintro rfl
    simp [hc, uv, uw] at h
  · rintro ⟨⟨x, dx, ax⟩, ⟨y, dy, by'⟩, ne⟩
    by_contra miss
    rw [ha, mem_insert, mem_singleton] at ax
    rw [hb, mem_insert, mem_singleton] at by'
    have dv : v ∈ d.val := by grind
    have dw : w ∈ d.val := by grind
    apply ne
    apply Subtype.ext
    rw [hc]
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      rw [mem_insert, mem_singleton] at hz
      grind
    · rw [d.property, card_pair vw]

variable (φ : Equiv.Perm (Edge n))
    (tri : ∀ a b c, Triangle a b c ↔ Triangle (φ a) (φ b) (φ c))

include tri in
theorem meet_map (a b : Edge n) : Meet a b ↔ Meet (φ a) (φ b) := by
  rw [meet_iff, meet_iff, φ.injective.eq_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨c, h⟩
    exact ⟨φ c, (tri a b c).mp h⟩
  · rintro ⟨d, h⟩
    obtain ⟨c, rfl⟩ := φ.surjective d
    exact ⟨c, (tri a b c).mpr h⟩

include tri in
theorem vertex (many : 2 < n) (u : Fin n) :
    ∃ t, ∀ e, u ∈ e.val ↔ t ∈ (φ e).val := by
  obtain ⟨v, vu, _⟩ := Fin.exists_ne_and_ne_of_two_lt u u many
  obtain ⟨w, wu, wv⟩ := Fin.exists_ne_and_ne_of_two_lt u v many
  let a := edge u v vu.symm
  let b := edge u w wu.symm
  let c := edge v w wv.symm
  have h : Triangle a b c := ⟨u, v, w, vu.symm, wu.symm, wv.symm, rfl, rfl, rfl⟩
  obtain ⟨t, p, q, tp, tq, pq, ha, hb, hc⟩ := (tri a b c).mp h
  refine ⟨t, fun e => ?_⟩
  rw [star (a := a) (b := b) (c := c) vu.symm wu.symm wv.symm rfl rfl rfl,
    star tp tq pq ha hb hc, meet_map φ tri e a, meet_map φ tri e b, φ.injective.ne_iff]

include tri in
theorem induced (many : 2 < n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (v : Fin n) (e : Edge n), v ∈ e.val ↔ σ v ∈ (φ e).val := by
  let f (v : Fin n) := Classical.choose (vertex φ tri many v)
  have good (v : Fin n) (e : Edge n) : v ∈ e.val ↔ f v ∈ (φ e).val :=
    Classical.choose_spec (vertex φ tri many v) e
  have inj : Function.Injective f := by
    intro i j same
    by_contra ne
    obtain ⟨k, ki, kj⟩ := Fin.exists_ne_and_ne_of_two_lt i j many
    have h := (good i (edge i k ki.symm)).mp (by simp [edge])
    rw [same, ← good] at h
    simp [edge, kj.symm] at h
    exact ne h.symm
  exact ⟨Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩, good⟩

theorem induced_of_parity (many : 2 < n)
    (par : ∀ a b c, EvenTriple a b c ↔ EvenTriple (φ a) (φ b) (φ c)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (v : Fin n) (e : Edge n), v ∈ e.val ↔ σ v ∈ (φ e).val := by
  exact induced φ (fun a b c => by rw [triangle_iff_even, triangle_iff_even, par]) many

/-- Support of a word in an edge-sign table, expressed on three named edges. -/
def supported {X : Type} (u : Edge n → X → Int) (a b c : Edge n) : Prop :=
  ∃ x, ∀ e, u e x = -1 ↔ e = a ∨ e = b ∨ e = c

/-- From edge matching in the form returned by the parity minimum calculation to
a single vertex permutation respecting all weights. The two support hypotheses
identify the sign tables with binary cycles on triples. -/
theorem weighted {X : Type} (many : 2 < n) (u v : Edge n → X → Int) (w z : Edge n → Int)
    (left : ∀ a b c, supported u a b c ↔ EvenTriple a b c)
    (right : ∀ a b c, supported v a b c ↔ EvenTriple a b c)
    (matched : ∃ g : Equiv.Perm (Edge n), ∀ e, v (g e) = u e ∧ z (g e) = w e) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j (h : i ≠ j),
      z (edge (σ i) (σ j) (σ.injective.ne h)) = w (edge i j h) := by
  obtain ⟨g, hg⟩ := matched
  have parity (a b c : Edge n) : EvenTriple a b c ↔ EvenTriple (g a) (g b) (g c) := by
    rw [← left, ← right]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, fun e => ?_⟩
      obtain ⟨d, rfl⟩ := g.surjective e
      simp only [(hg d).1, hx d, g.injective.eq_iff]
    · rintro ⟨x, hx⟩
      refine ⟨x, fun e => ?_⟩
      simp only [← (hg e).1, hx (g e), g.injective.eq_iff]
  obtain ⟨σ, acts⟩ := induced_of_parity g many parity
  refine ⟨σ, fun i j h => ?_⟩
  have pair : g (edge i j h) = edge (σ i) (σ j) (σ.injective.ne h) := by
    apply Subtype.ext
    ext t
    obtain ⟨r, rfl⟩ := σ.surjective t
    rw [← acts]
    simp only [edge, mem_insert, mem_singleton, σ.injective.eq_iff]
  rw [← pair, (hg _).2]

#print axioms has_endpoint
#print axioms other
#print axioms triangle_iff_even
#print axioms meet_iff
#print axioms star
#print axioms meet_map
#print axioms vertex
#print axioms induced
#print axioms induced_of_parity
#print axioms weighted

end Homology180.Stars
