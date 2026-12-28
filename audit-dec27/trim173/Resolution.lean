import Maps
import LK
import DepthHierarchy.Definitions.OtherSystems

/- For the d = 0 application a short proof and a hard proof have different
cost measures. The same substitution preserves both costs simultaneously. -/
namespace Trim173.Resolution
open ProofSystems DepthHierarchy Complexity
open Sequents (litMap substitution)

variable (g : Nat → Nat) {F G : CNF Nat} {k : Nat}

def lineMap (D : DNF Nat) : DNF Nat := D.map (List.map (litMap g))

theorem costs (L : List (DNF Nat)) :
    Res.size (L.map (lineMap g)) = Res.size L ∧ (L.map (lineMap g)).length = L.length := by
  refine ⟨?_, List.length_map _⟩
  simp only [Res.size, lineMap, List.map_map, Function.comp_def, List.length_map]

theorem widths (D : DNF Nat) : (lineMap g D).WidthAtMost k ↔ D.WidthAtMost k := by
  constructor
  · intro h t ht
    simpa only [List.length_map] using h _ (List.mem_map_of_mem ht)
  · intro h t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    simpa only [List.length_map] using h s hs

theorem inference (cover : ∀ C ∈ F, C.map (litMap g) ∈ G)
    {L : List (DNF Nat)} {D : DNF Nat} (h : Res.Infers F L D) :
    Res.Infers G (L.map (lineMap g)) (lineMap g D) := by
  cases h with
  | clause hc =>
    simpa only [lineMap, List.map_map, Function.comp_def, List.map_cons, List.map_nil]
      using Res.Infers.clause (cover _ hc)
  | excludedMiddle y =>
    simp only [lineMap, List.map_cons, List.map_nil, litMap]
    exact .excludedMiddle (g y)
  | weaken sub => exact .weaken (List.map_subset _ sub)
  | and _ sub =>
    simp only [lineMap, List.map_cons, List.map_nil]
    apply Res.Infers.and
    simpa only [List.map_append] using List.map_subset (litMap g) sub
  | cut t D =>
    simp only [lineMap, List.map_cons, List.map_nil, List.map_append]
    simpa only [List.map_map, Function.comp_def, List.map_cons, List.map_nil, litMap, negate]
      using Res.Infers.cut (τ := G) (t.map (litMap g)) (D.map (List.map (litMap g)))

theorem derivation (cover : ∀ C ∈ F, C.map (litMap g) ∈ G)
    {L : List (DNF Nat)} (h : Derivation (Res.Infers F) L) :
    Derivation (Res.Infers G) (L.map (lineMap g)) := by
  induction h with
  | nil => exact .nil
  | cons _ step sub ih => exact .cons ih (inference g cover step) (List.map_subset _ sub)

variable {A B : ThreeCNF} {a : A.Var → Nat} {b : B.Var → Nat}

theorem transport (h : Hom A B) (ha : A.Renamed a F) (hb : B.Renamed b G)
    {L : List (DNF Nat)} (r : Res.Refutation k F L) :
    ∃ M, Res.Refutation k G M ∧ Res.size M = Res.size L ∧ M.length = L.length := by
  obtain ⟨f, _, cover⟩ := substitution h ha hb
  refine ⟨L.map (lineMap f), ⟨derivation f cover r.derivation, ?_, ?_⟩, costs f L⟩
  · exact List.mem_map.mpr ⟨[], r.empty, rfl⟩
  · intro D hD
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
    exact (widths f E).mpr (r.width E hE)

def Attain (k : Nat) (Φ : CNF Nat) (s l : Nat) : Prop :=
  ∃ M, Res.Refutation k Φ M ∧ Res.size M = s ∧ M.length = l

/-- No positive-width restriction is needed to compare the two presentations. -/
theorem attainable_pairs (h : Both A B) (ha : A.Renamed a F) (hb : B.Renamed b G)
    (k s l : Nat) : Attain k F s l ↔ Attain k G s l := by
  obtain ⟨⟨m⟩, ⟨n⟩⟩ := h
  constructor
  · rintro ⟨L, r, rfl, rfl⟩
    exact transport m ha hb r
  · rintro ⟨L, r, rfl, rfl⟩
    exact transport n hb ha r

/-- The pointwise conclusions of Corollary 15.5 with the target's input-size
bound supplied separately. Both exponents stay unchanged. -/
theorem res_separation (h : Both A B) (ha : A.Renamed a F) (hb : B.Renamed b G)
    (k n c : Nat) (bound : G.size ≤ n ^ c)
    (easy : ∃ L, Res.Refutation (k + 1) F L ∧ Res.size L ≤ n ^ c)
    (hard : ∀ L, Res.Refutation k F L → 2 ^ n ≤ L.length) :
    G.WidthAtMost 3 ∧ G.size ≤ n ^ c ∧
      (∃ M, Res.Refutation (k + 1) G M ∧ Res.size M ≤ n ^ c) ∧
      (∀ M, Res.Refutation k G M → 2 ^ n ≤ M.length) := by
  obtain ⟨⟨m⟩, ⟨p⟩⟩ := h
  refine ⟨?_, bound, ?_, ?_⟩
  · intro C hc
    obtain ⟨i, rfl⟩ := (hb.mem_iff C).mp hc
    simp [ThreeCNF.clause]
  · obtain ⟨L, r, le⟩ := easy
    obtain ⟨M, r', eq, _⟩ := transport m ha hb r
    exact ⟨M, r', eq.le.trans le⟩
  · intro M r
    obtain ⟨L, r', _, eq⟩ := transport p hb ha r
    exact (hard L r').trans eq.le

#print axioms costs
#print axioms widths
#print axioms inference
#print axioms derivation
#print axioms transport
#print axioms attainable_pairs
#print axioms res_separation
end Trim173.Resolution
