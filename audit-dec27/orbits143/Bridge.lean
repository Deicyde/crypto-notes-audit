import FiveNGates.Decompositions

/- Input cells and representation counts on the actual full-cut products. -/
noncomputable section
namespace FiveNGates.Audit

open Finset Classical

variable {n : ℕ} {β : Type} {view : Bool → BitString n → β}

abbrev Shares (n : ℕ) := BitString n × BitString n

def move (c : BitString n) (p : Shares n) : Shares n := (p.1 + c, p.2 + c)

def inside (S : Sumset n) (p : Shares n) : Prop := p.1 ∈ S.A ∧ p.2 ∈ S.B

def sums (S : Sumset n) : Set (BitString n) := {x | ∃ p, inside S p ∧ p.1 + p.2 = x}

theorem moved_mem (A : Finset (BitString n)) (a c : BitString n) :
    a + c ∈ A.image (· + c) ↔ a ∈ A := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := mem_image.mp h
    exact add_right_cancel he ▸ hb
  · exact fun h => mem_image_of_mem _ h

theorem equivariant (v : Bool → BitString n → β) (p : Shares n) (c : BitString n) :
    alternatives v (move c p) = (alternatives v p).shift c := by
  apply Sumset.ext
  · apply Finset.ext
    intro a
    obtain ⟨b, rfl⟩ := (Equiv.addRight c).surjective a
    change b + c ∈ (alternatives v (move c p)).A ↔
      b + c ∈ (alternatives v p).A.image (· + c)
    rw [moved_mem]
    simp only [alternatives, move, mem_filter, mem_univ, true_and, shift_add_shift]
  · apply Finset.ext
    intro a
    obtain ⟨b, rfl⟩ := (Equiv.addRight c).surjective a
    change b + c ∈ (alternatives v (move c p)).B ↔
      b + c ∈ (alternatives v p).B.image (· + c)
    rw [moved_mem]
    simp only [alternatives, move, mem_filter, mem_univ, true_and, shift_add_shift]

theorem transport (p q : Shares n) (he : p.1 + p.2 = q.1 + q.2) :
    move (p.1 + q.1) p = q := by
  have hf : p.1 + (p.1 + q.1) = q.1 := by rw [← add_assoc, ZModModule.add_self, zero_add]
  apply Prod.ext hf
  have hs := (shift_add_shift p.1 p.2 (p.1 + q.1)).trans he
  rw [hf] at hs
  exact add_left_cancel hs

theorem preserves_sums (S : Sumset n) (c : BitString n) : sums (S.shift c) = sums S := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, he⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.mp (show a ∈ S.A.image (· + c) from ha)
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (show b ∈ S.B.image (· + c) from hb)
    exact ⟨(s,t), ⟨hs,ht⟩, (shift_add_shift s t c).symm.trans he⟩
  · rintro ⟨p, ⟨ha,hb⟩, he⟩
    exact ⟨move c p, ⟨(moved_mem _ _ c).mpr ha, (moved_mem _ _ c).mpr hb⟩,
      (shift_add_shift _ _ _).trans he⟩

theorem same_cell (h : Combinable view) (p q : Shares n) (x : BitString n)
    (hp : x ∈ sums (alternatives view p)) (hq : x ∈ sums (alternatives view q)) :
    sums (alternatives view p) = sums (alternatives view q) := by
  obtain ⟨a, ha, ea⟩ := hp
  obtain ⟨b, hb, eb⟩ := hq
  have bs := congrArg (alternatives view) (transport a b (ea.trans eb.symm))
  rw [equivariant, (h.alternatives_eq_iff p a).mpr ha, (h.alternatives_eq_iff q b).mpr hb] at bs
  rw [← bs, preserves_sums]

theorem cover (v : Bool → BitString n → β) (x : BitString n) :
    x ∈ sums (alternatives v (x,0)) :=
  ⟨(x,0), by simp [inside, alternatives], add_zero x⟩

abbrev Periods (S : Sumset n) := {c : BitString n // S.shift c = S}

abbrev Reps (S : Sumset n) (x : BitString n) :=
  {q : Shares n // inside S q ∧ q.1 + q.2 = x}

def fiberEquiv (h : Combinable view) (p : Shares n) (x : BitString n)
    (a : Reps (alternatives view p) x) :
    Periods (alternatives view p) ≃ Reps (alternatives view p) x where
  toFun c := ⟨move c.val a.val, by
    apply (h.alternatives_eq_iff p _).mp
    rw [equivariant, (h.alternatives_eq_iff p a.val).mpr a.property.1, c.property],
    (shift_add_shift _ _ c.val).trans a.property.2⟩
  invFun b := ⟨a.val.1 + b.val.1, by
    have eq := congrArg (alternatives view) (transport a.val b.val (a.property.2.trans b.property.2.symm))
    rw [equivariant, (h.alternatives_eq_iff p a.val).mpr a.property.1,
      (h.alternatives_eq_iff p b.val).mpr b.property.1] at eq
    exact eq⟩
  left_inv c := by
    apply Subtype.ext
    change a.val.1 + (a.val.1 + c.val) = c.val
    rw [← add_assoc, ZModModule.add_self, zero_add]
  right_inv b := Subtype.ext (transport a.val b.val (a.property.2.trans b.property.2.symm))

theorem multiplicity (h : Combinable view) (p : Shares n) (x : BitString n)
    (hx : x ∈ sums (alternatives view p)) :
    Nat.card (Reps (alternatives view p) x) = Nat.card (Periods (alternatives view p)) := by
  obtain ⟨a, ha⟩ := hx
  exact Nat.card_congr (fiberEquiv h p x ⟨a,ha⟩).symm

#print axioms equivariant
#print axioms transport
#print axioms preserves_sums
#print axioms same_cell
#print axioms cover
#print axioms fiberEquiv
#print axioms multiplicity

end FiveNGates.Audit
