import Alternation
import Combine
import SizeDepth.LowerBound.Reduction

/-!
# Print strict 3-QBF without charging polynomial time on the whole input

Pass over the table pieces twice, once for auxiliary variables and once
for clauses. Each piece is processed in polynomial time in the short
descriptor and row index. The original global print bound is retained.
-/

noncomputable section

namespace SizeDepth.Strict
open Complexity ProofSystems Reduction Function

abbrev Binders := List (Bool × Binary ℕ)

def Ready (Φ : QuantifiedFormula) : Prop :=
  (∃ q, Φ.1 = alternate q) ∧ ∀ C ∈ Φ.2, C.length ≤ 3

theorem distribute {α β γ : Type} (f : List α → List β)
    (zero : f [] = []) (add : ∀ a b, f (a ++ b) = f a ++ f b)
    (l : List γ) (g : γ → List α) :
    f (l.flatMap g) = l.flatMap fun i => f (g i) := by
  induction l with
  | nil => exact zero
  | cons x xs ih => rw [List.flatMap_cons, add, ih, List.flatMap_cons]

variable {e : List Bool → Tree} {N T : List Bool → ℕ}

theorem emit_base (I : Type) [Finite I] [Coded I]
    (he : InTime (fun x => x) (fun x => (e x).word) T) (hN : BTime e N) :
    Printable e N T fun x => items (alternate (basePrefix (quantifiers I (N x)))) := by
  have one (c : Fin 4) : Printable e N T fun x => items (alternate (basePrefix (column I (N x) c))) := by
    have emit (index : I → ℕ) := Printable.pieces he hN
      (fun _ j _ => alternate (basePrefix ((allOf I).map fun b =>
        (isUniversal c j, Binary.mk (Nat.card (Fin 4 × I) * j + index b)))))
      (alt_time.call (base_time.call (by polytime)))
    exact (emit fun b => (Finite.equivFin _ (c, b)).val).congr fun x => by
      simp only [column,spellOut,variableOf,List.flatMap_map,List.map_map,comp_def,
        distribute basePrefix base_empty base_append,distribute alternate alt_empty alt_append]
  exact ((one 0).append ((one 1).append ((one 2).append (one 3)))).congr fun x => by
    simp [quantifiers,items,base_append,base_empty,alt_append,alt_empty]

theorem emit (I : Type) [Finite I] [Coded I]
    (he : InTime (fun x => x) (fun x => (e x).word) T) (hN : BTime e N)
    (P : List Bool → ℕ → Option Bool → CNF (Binary ℕ))
    (quick : PTime (ext (ext e fun _ => Binary ℕ) fun _ => Option Bool)
      fun p => P p.1.1 p.1.2.val p.2)
    (closed : ∀ x, QuantifiedFormula.IsClosed (quantifiers I (N x),
      (List.range (N x)).flatMap fun k => P x k x[k]?)) :
    ∃ Φ : List Bool → QuantifiedFormula, Printable e N T (fun x => encode (Φ x)) ∧
      ∀ x, (Φ x).IsClosed ∧ Ready (Φ x) ∧ (encode (Φ x) ∈ QBF ↔
        encode (quantifiers I (N x), (List.range (N x)).flatMap fun k => P x k x[k]?) ∈ QBF) := by
  let old x := quantifiers I (N x)
  let aux (x : List Bool) (k : ℕ) (s : Option Bool) := auxPrefix ⟨N x⟩ ⟨k⟩ (P x k s)
  let clauses (x : List Bool) (k : ℕ) (s : Option Bool) := body ⟨N x⟩ ⟨k⟩ (P x k s)
  let q x := basePrefix (old x) ++ (List.range (N x)).flatMap fun k => aux x k x[k]?
  let m x := (List.range (N x)).flatMap fun k => clauses x k x[k]?
  have arg : PTime (ext (ext e fun _ => Binary ℕ) fun _ => Option Bool)
      (fun p => (Binary.mk (N p.1.1), p.1.2, P p.1.1 p.1.2.val p.2)) :=
    hN.weaken.weaken.pair (PTime.var.weaken.pair quick)
  have extra := Printable.pieces he hN (fun x k s => alternate (aux x k s))
    (alt_time.call (aux_time.call arg))
  have bits := Printable.pieces he hN (fun x k s => evenMatrix (clauses x k s))
    (even_time.call (body_time.call arg))
  have hq : Printable e N T (fun x => items (alternate (q x))) :=
    ((emit_base I he hN).append extra).congr fun x => by
      simp only [q,old,alt_append,distribute alternate alt_empty alt_append,items,List.flatMap_append]
  have hm : Printable e N T (fun x => items (evenMatrix (m x))) :=
    bits.congr fun x => by simp only [m,distribute evenMatrix even_empty even_append]
  refine ⟨fun x => (alternate (q x),evenMatrix (m x)),?_,fun x => ?_⟩
  · exact ((Printable.const [true]).append ((hq.append (.const [false])).append
      (hm.append (.const [false])))).congr fun x => by
        rw [← encode_eq_items, ← encode_eq_items]; rfl
  · obtain ⟨hc,hw,hs⟩ := combine (old x) (N x) (fun k => P x k x[k]?) (closed x)
    exact ⟨alt_closed hc,⟨⟨q x,rfl⟩,even_width hw⟩,(alt_correct hc).trans hs⟩

#print axioms emit_base
#print axioms emit
end SizeDepth.Strict
