import PolyhedronDiameter.DistanceLayers
import Hall

/- For one fixed root, interval coverage suffices for the paper's layer
   argument. This need not assume connected supports for every label. -/
namespace Audit219
open Finset PolyhedronDiameter

variable {V H : Type} [Fintype H] [DecidableEq H]

theorem interval_system (G : SimpleGraph V) (o : V) (D : ℕ)
    (present : ∀ i ≤ D, ∃ x, G.dist o x = i)
    (B : V → Finset H) (unique : Function.Injective B)
    (between : ∀ (x y : V) (i : ℕ) (S : Finset H), S ⊆ B x → S ⊆ B y →
      G.dist o x ≤ i → i ≤ G.dist o y → ∃ z, G.dist o z = i ∧ S ⊆ B z) :
    IsLayerSystem ((List.range (D + 1)).map (layer G (fun v => (B v).powerset) o)) := by
  let L := layer G (fun v => (B v).powerset) o
  have mem {S : Finset H} {i : ℕ} : S ∈ L i ↔ ∃ x, G.dist o x = i ∧ S ⊆ B x := by
    simp only [L, mem_layer, mem_powerset]
  have owner {S : Finset H} {i : ℕ} (h : Maximal (· ∈ L i) S) :
      ∃ x, G.dist o x = i ∧ S = B x := by
    obtain ⟨x,eq,sub⟩ := mem.mp h.1
    exact ⟨x,eq,(h.eq_of_ge (mem.mpr ⟨x,eq,Subset.rfl⟩) sub).symm⟩
  change IsLayerSystem ((List.range (D+1)).map L)
  refine ⟨⟨?_,?_⟩, List.pairwise_map.mpr (List.pairwise_lt_range.imp ?_)⟩
  · intro K hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    obtain ⟨x,eq⟩ := present i (Nat.le_of_lt_succ (List.mem_range.mp hi))
    refine ⟨mem.mpr ⟨x,eq,empty_subset _⟩, ?_⟩
    intro S T sub h
    obtain ⟨y,e,inc⟩ := mem.mp h
    exact mem.mpr ⟨y,e,Subset.trans sub inc⟩
  · intro K L' M order S hs
    obtain ⟨i,j,k,seq,rfl,rfl,rfl⟩ := three_of_map order
    have asc : (i < j ∧ i < k) ∧ j < k := by simpa using List.pairwise_lt_range.sublist seq
    obtain ⟨x,hx,sx⟩ := mem.mp (mem_inter.mp hs).1
    obtain ⟨y,hy,sy⟩ := mem.mp (mem_inter.mp hs).2
    exact mem.mpr (between x y j S sx sy (by omega) (by omega))
  · intro i j lt S hi hj
    obtain ⟨x,hx,eq⟩ := owner hi
    obtain ⟨y,hy,ey⟩ := owner hj
    have := unique (eq.symm.trans ey)
    exact lt.ne (hx.symm.trans ((congrArg (G.dist o) this).trans hy))

theorem three_dimensional {J : Type} [Fintype J] [DecidableEq V]
    (G : SimpleGraph V) (o : V) (D : ℕ)
    (present : ∀ i ≤ D, ∃ x, G.dist o x = i) (bound : ∀ x, G.dist o x ≤ D)
    (tight : V → Finset H) (facet : J → H) (atLevel : J → ℕ) (ends : J → Finset V)
    (data : ∀ j, ∀ v ∈ ends j, G.dist o v = atLevel j ∧ facet j ∈ tight v)
    (sparse : ∀ s : Finset J, s.card ≤ 3 * (s.biUnion ends).card)
    (jobs : ∀ (x y : V) (i : ℕ) (f : H), f ∈ tight x → f ∈ tight y →
      G.dist o x < i → i < G.dist o y → ∃ j, atLevel j = i ∧ facet j = f)
    (rich : ∀ v, 3 ≤ (tight v).card)
    (pairs : ∀ (x y : V) (S : Finset H), 2 ≤ S.card → S ⊆ tight x → S ⊆ tight y →
      G.dist o y ≤ G.dist o x + 1)
    (triples : ∀ (x y : V) (S : Finset H), S.card = 3 → S ⊆ tight x → S ⊆ tight y → x = y) :
    ∃ B : V → Finset H, (∀ v, B v ⊆ tight v ∧ (B v).card = 3) ∧
      IsLayerSystem ((List.range (D + 1)).map (layer G (fun v => (B v).powerset) o)) := by
  obtain ⟨B,hB,ok⟩ := planar tight (G.dist o) facet atLevel ends data sparse jobs rich
    (fun _ y i _ h => present i (h.le.trans (bound y))) pairs
  have inj : Function.Injective B := by
    intro x y eq
    exact triples x y _ (hB x).2 (hB x).1 (eq.symm ▸ (hB y).1)
  exact ⟨B,hB,interval_system G o D present B inj ok⟩

#print axioms interval_system
#print axioms three_dimensional
end Audit219
