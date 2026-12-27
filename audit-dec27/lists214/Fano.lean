import Std

namespace Audit214

def lines : List (List Nat) :=
  [[1,2,3], [1,4,5], [1,6,7], [2,4,6], [2,5,7], [3,4,7], [3,5,6]]

/-- Every two-coloring of the seven magnitudes has a monochromatic line. -/
theorem mono (c : Nat → Bool) : ∃ l ∈ lines, ∃ b : Bool, ∀ i ∈ l, c i = b := by
  have h : ∀ a b d e f g i : Bool,
      ∃ l ∈ [[a,b,d],[a,e,f],[a,g,i],[b,e,g],[b,f,i],[d,e,i],[d,f,g]],
        ∃ s : Bool, ∀ t ∈ l, t = s := by decide
  specialize h (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)
  change ∃ l ∈ lines.map (List.map c), ∃ s : Bool, ∀ t ∈ l, t = s at h
  obtain ⟨l,hl,b,same⟩ := h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  exact ⟨k,hk,b,fun j hj => same _ (List.mem_map_of_mem hj)⟩

theorem collision (p q : List Nat → Nat)
    (plus : ∀ l ∈ lines, p l ∈ l) (minus : ∀ l ∈ lines, q l ∈ l) :
    ∃ l ∈ lines, ∃ k ∈ lines, p l = q k := by
  obtain ⟨k,hk,b,same⟩ := mono (fun n => decide (n ∈ lines.map p))
  have hp := same (p k) (plus k hk)
  have hq := same (q k) (minus k hk)
  have h : q k ∈ lines.map p :=
    of_decide_eq_true (hq.trans (hp.symm.trans (decide_eq_true (List.mem_map_of_mem (f:=p) hk))))
  obtain ⟨l,hl,he⟩ := List.mem_map.mp h
  exact ⟨l,hl,k,hk,he⟩

#print axioms mono
#print axioms collision
end Audit214
