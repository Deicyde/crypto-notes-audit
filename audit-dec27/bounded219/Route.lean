import Mathlib

/-! Walks for the retained labels. All supports are taken in the original graph,
as in the connected field of PolyhedronDiameter.IsLabeling. -/
namespace Audit219

variable {X : Type*} {G : SimpleGraph X} {S P H M : Set X} {u v w : X}

/-- A walk using only owners of the label under consideration. -/
def Route (G : SimpleGraph X) (S : Set X) (u v : X) : Prop :=
  ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ S

def Routes (G : SimpleGraph X) (S : Set X) : Prop :=
  ∀ u v, u ∈ S → v ∈ S → Route G S u v

theorem Route.stay (hu : u ∈ S) : Route G S u u :=
  ⟨.nil, fun _ hx => (SimpleGraph.Walk.mem_support_nil_iff.mp hx).symm ▸ hu⟩

theorem Route.edge (hu : u ∈ S) (hv : v ∈ S) (e : G.Adj u v) : Route G S u v := by
  refine ⟨e.toWalk, fun x hx => ?_⟩
  rw [e.support_toWalk, List.mem_cons, List.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu
  · exact hv

theorem Route.mono (h : Route G P u v) (sub : P ⊆ S) : Route G S u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun x hx => sub (hp x hx)⟩

theorem Route.symm (h : Route G S u v) : Route G S v u := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, fun x hx => hp x ?_⟩
  rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx

theorem Route.trans (h : Route G S u v) (k : Route G S v w) : Route G S u w := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  exact ⟨p.append q, fun x hx =>
    (SimpleGraph.Walk.mem_support_append_iff p q |>.mp hx).elim (hp x) (hq x)⟩

/-- For a label with just one connected anchor set, every other owner
can enter it in a single step. Empty sets are allowed. -/
theorem one_anchor (sub : P ⊆ S) (connected : Routes G P)
    (attach : ∀ x ∈ S, x ∉ P → ∃ y ∈ P, G.Adj x y) :
    ∀ u v, u ∈ S → v ∈ S → ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ S := by
  have enter (x : X) (hx : x ∈ S) : ∃ y ∈ P, Route G S x y := by
    by_cases h : x ∈ P
    · exact ⟨x, h, .stay hx⟩
    obtain ⟨y, hy, e⟩ := attach x hx h
    exact ⟨y, hy, .edge hx (sub hy) e⟩
  intro u v hu hv
  obtain ⟨a, ha, left⟩ := enter u hu
  obtain ⟨b, hb, right⟩ := enter v hv
  exact (left.trans ((connected a b ha hb).mono sub)).trans right.symm

/-- For a compatible sign label, use low and high anchor sets P and H.
Each retained middle owner meets both sets, and one such owner suffices
to join them. No disjointness or connectivity of M is required. -/
theorem two_anchors (low : P ⊆ S) (high : H ⊆ S) (middle : M ⊆ S)
    (cover : S ⊆ P ∪ H ∪ M) (pconn : Routes G P) (hconn : Routes G H)
    (existsMiddle : M.Nonempty)
    (attach : ∀ m ∈ M, (∃ a ∈ P, G.Adj m a) ∧ (∃ b ∈ H, G.Adj m b)) :
    ∀ u v, u ∈ S → v ∈ S → ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ S := by
  obtain ⟨m, hm⟩ := existsMiddle
  obtain ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩ := attach m hm
  have fromLow (x : X) (hx : x ∈ P) : Route G S x m :=
    ((pconn x a hx ha).mono low).trans (.edge (low ha) (middle hm) ea.symm)
  have reach (x : X) (hx : x ∈ S) : Route G S x m := by
    rcases cover hx with (hp | hh) | hmid
    · exact fromLow x hp
    · exact ((hconn x b hh hb).mono high).trans (.edge (high hb) (middle hm) eb.symm)
    · obtain ⟨y, hy, e⟩ := (attach x hmid).1
      exact (Route.edge hx (low hy) e).trans (fromLow y hy)
  intro u v hu hv
  exact (reach u hu).trans (reach v hv).symm

#print axioms one_anchor
#print axioms two_anchors
end Audit219
