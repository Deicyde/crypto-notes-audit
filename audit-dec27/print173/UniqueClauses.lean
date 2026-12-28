import Helpers

/-! Interpret each loop as a product of lists of indices. The leading
letter separates the six blocks. The tail recovers every loop index. -/
namespace Print173
open DepthHierarchy DepthHierarchy.Listing List

namespace ClauseBlocks
variable {α β γ : Type}

/-- Rewrite a product enumeration in the flatMap order of the generator. -/
theorem expand {xs : List α} {ys : List β} {f : α × β → γ} :
    (xs ×ˢ ys).map f = xs.flatMap fun x => ys.map fun y => f (x,y) := by
  change (xs.flatMap fun x => ys.map (Prod.mk x)).map f = _
  simp only [List.map_flatMap, List.map_map, Function.comp_def]

def Below (n : ℕ) (xs : List Word) : Prop :=
  xs.Nodup ∧ ∀ t w, t :: w ∈ xs → t < n

theorem add_block {n : ℕ} {xs : List Word} {ys : List α}
    (prev : Below n xs) (hy : ys.Nodup) (f : α → Word) (inj : Function.Injective f) :
    Below (n+1) (xs ++ ys.map fun y => n :: f y) := by
  have one : Function.Injective (fun y => n :: f y) :=
    fun _ _ e => inj (List.cons.inj e).2
  refine ⟨unique_cat prev.1 (hy.map one) ?_, ?_⟩
  · intro z hz hz'
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz'
    exact (lt_irrefl n) (prev.2 _ _ hz)
  · intro t w hw
    rcases List.mem_append.mp hw with earlier | here
    · exact Nat.lt_succ_of_lt (prev.2 _ _ earlier)
    obtain ⟨y,_,eq⟩ := List.mem_map.mp here
    rw [← (List.cons.inj eq).1]
    exact Nat.lt_succ_self _

end ClauseBlocks

open ClauseBlocks

theorem unique_clauses {L : Listing ℕ} (hv : L.1.Nodup) (hc : (L.2.map Prod.fst).Nodup)
    (q K : ℕ) : ((liftedClauses q K L).map Prod.fst).Nodup := by
  have ch := unique_chains hv hc
  have rk : (range K).Nodup := List.nodup_range
  have rq : (range q).Nodup := List.nodup_range
  have bp : bools.Nodup := by decide
  have pp : (pieces K).Nodup := List.nodup_range
  have r3 : (range 3).Nodup := List.nodup_range
  have zero : Below 0 [] := ⟨List.nodup_nil, by simp⟩
  have roots := add_block zero (rk.product rq)
    (fun ⟨r,w⟩ => [r,w]) (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)
  have someP := add_block roots (ch.product (rq.product (bp.product (rk.product pp))))
    (fun ⟨c,i,b,r,p⟩ => i :: b.toNat :: r :: p :: c) (by
      rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
      simp [toNat_inj]
      tauto)
  have oneP := add_block someP (ch.product (rq.product (bp.product (rk.product rk.offDiag))))
    (fun ⟨c,i,b,r,s,t⟩ => i :: b.toNat :: r :: s :: t :: c) (by
      rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
      simp [toNat_inj]
      tauto)
  have colors := add_block oneP (ch.product (rq.product (rk.product (rk.product (rq.product bp)))))
    (fun ⟨c,i,r,s,w,b⟩ => i :: r :: s :: w :: b.toNat :: c) (by
      rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
      simp [toNat_inj]
      tauto)
  have values := add_block colors
    (hc.product (r3.product (rq.product (rk.product (rk.product bp)))))
    (fun ⟨c,j,i,r,s,b⟩ => [c,j,i,r,s,b.toNat]) (by
      rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
      simp [toNat_inj])
  have rows := add_block values (hc.product rk)
    (fun ⟨c,r⟩ => [c,r]) (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)
  simpa only [liftedClauses, List.map_append, List.map_flatMap, List.map_map,
    Function.comp_def, expand, List.flatMap_map, List.nil_append, rootEntry,
    somePartnerEntry, onePartnerEntry, sameColorEntry, sameValueEntry, rowEntry] using rows.1

#print axioms ClauseBlocks.expand
#print axioms ClauseBlocks.add_block
#print axioms unique_clauses
end Print173
