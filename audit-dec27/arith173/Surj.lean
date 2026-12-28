import Order
import Names

/-! Covering every lifted arithmetic clause, given coverage of the
previous addresses and of its arithmetic clause predicate.
The case decomposition follows Note 173, Arithmetic/Provable/Decoding.lean (CC0). -/
namespace ArithCheck173
open ProofSystems DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable

theorem covers_split {V : Type} {m : ℕ} (e : V → ℕ) (name : ℕ) (aux : Fin (m+1) → V)
    (lit : Fin m → ProofSystems.Literal V) (f : ℕ → ℕ)
    (ha : ∀ i, e (aux i) = pair i.val name)
    (hl : ∀ i, writeLit e (lit i) = f i.val)
    {C : Fin 3 → ℕ} (h : Split name m f C) :
    ∃ p, (fun j => writeLit e (split aux lit p j)) = C := by
  obtain rfl | ⟨i,hi,rfl⟩ | rfl := h
  · refine ⟨.first,?_⟩
    funext j
    fin_cases j <;> exact congrArg (fun v => literal v false) (ha 0)
  · lift i to Fin m using hi
    refine ⟨.step i,?_⟩
    funext j
    fin_cases j
    · exact congrArg (fun v => literal v true) (ha i.castSucc)
    · exact hl i
    · exact congrArg (fun v => literal v false) (ha i.succ)
  · refine ⟨.last,?_⟩
    funext j
    fin_cases j <;> exact congrArg (fun v => literal v true) (ha (Fin.last m))

namespace Encoding
variable {η : Family} {a : ℕ} {A : ThreeCNF} (E : Encoding η a A)
  {C : Fin 3 → ℕ}

theorem covers_root (h : RootClause a C) :
    ∃ c, writeRow (lift a a A) E.next c = C := by
  obtain ⟨r,hr,w,hw,u,_,v,hv,eq,rfl⟩ := h
  lift r to Fin (Lift.rows a a) using hr
  lift w to Fin a using hw
  obtain rfl : r.val % a = v := by rw [eq,Nat.mul_add_mod,Nat.mod_eq_of_lt hv]
  refine ⟨Lift.Clause.root r w,?_⟩
  change (fun j => writeLit E.next (Lift.lit (Lift.Clause.root r w) j)) = _
  funext j
  by_cases z : r.val = 0
  · fin_cases j <;> simp [Lift.lit,writeLit,next,table,unitClause,z]
  · by_cases e : r.val % a = w.val <;> fin_cases j <;>
      simp [Lift.lit,writeLit,next,table,unitClause,z,e]

theorem covers_chain (ch : Lift.Chain A) (h : ChainClause a (E.chain ch) C) :
    ∃ c, writeRow (lift a a A) E.next c = C := by
  obtain ⟨i,hi,r,hr,b,h⟩ := h
  lift i to Fin a using hi
  lift r to Fin (Lift.rows a a) using hr
  obtain h | ⟨s,hs,t,ht,ne,rfl⟩ | ⟨s,hs,w,hw,rfl⟩ := h
  · obtain ⟨p,e⟩ := covers_split E.next (tuple [(E.chain ch).name,i.val,b.toNat,r.val])
      (Lift.Var.aux ch i b r) (fun s => (Lift.partner ch i b r s,true))
      (fun s => literal (partner (E.chain ch) i.val b r.val s) true)
      (fun _ => rfl) (fun s => congrArg (fun x => literal x true) (E.partner_at ch i b r s)) h
    exact ⟨Lift.Clause.somePartner ch i b r p,e⟩
  · lift s to Fin (Lift.rows a a) using hs
    lift t to Fin (Lift.rows a a) using ht
    have diff : s ≠ t := fun e => ne (congrArg Fin.val e)
    refine ⟨Lift.Clause.onePartner ch i b r s t diff,?_⟩
    change (fun j => writeLit E.next (Lift.lit (.onePartner ch i b r s t diff) j)) = _
    funext j
    fin_cases j <;> simp [Lift.lit,writeLit,partner_at]
  · lift s to Fin (Lift.rows a a) using hs
    lift w to Fin a using hw
    refine ⟨Lift.Clause.sameColor ch i r s w b,?_⟩
    change (fun j => writeLit E.next (Lift.lit (.sameColor ch i r s w b) j)) = _
    funext j
    fin_cases j <;> simp [Lift.lit,writeLit,next,table_at]

theorem covers_value (c : A.Clause) (j : Fin 3) (h : ValueClause a (E.row c) j C) :
    ∃ p, writeRow (lift a a A) E.next p = C := by
  obtain ⟨i,hi,r,hr,s,hs,b,rfl⟩ := h
  lift i to Fin a using hi
  lift r to Fin (Lift.rows a a) using hr
  lift s to Fin (Lift.rows a a) using hs
  refine ⟨Lift.Clause.sameValue c j i r s b,?_⟩
  funext p
  fin_cases p
  · rfl
  · exact E.holds_at c j i.castSucc r (!b)
  · exact E.holds_at c j i.succ s b

theorem covers_row (c : A.Clause) (h : RowClause a (E.row c) C) :
    ∃ p, writeRow (lift a a A) E.next p = C := by
  obtain ⟨r,hr,rfl⟩ := h
  lift r to Fin (Lift.rows a a) using hr
  refine ⟨Lift.Clause.row c r,?_⟩
  funext j
  fin_cases j <;> exact E.holds_at c _ (Fin.last a) r true

/-- Variables must cover the entire old numerical address range.
Covering only the variables that occur in old clauses would not supply
the variable chains that the arithmetic predicate can request. -/
theorem covers_next (hv : ∀ y, y ≤ η.bound a → ∃ v, E.var v = y)
    (hc : ∀ C, η.Has a C → ∃ c, E.row c = C) (C : Fin 3 → ℕ) (h : η.lift.Has a C) :
    ∃ c, writeRow (lift a a A) E.next c = C := by
  change LiftClause η a C at h
  obtain h | ⟨y,hy,h⟩ | h := h
  · exact E.covers_root h
  · obtain ⟨v,rfl⟩ := hv y hy
    exact E.covers_chain (.toVar v) h
  · obtain ⟨D,hD,h⟩ := h.exists
    obtain ⟨c,rfl⟩ := hc D hD
    obtain h | ⟨j,h|h⟩ := h
    · exact E.covers_row c h
    · exact E.covers_chain (.toClause c j) h
    · exact E.covers_value c j h

#print axioms ArithCheck173.covers_split
#print axioms covers_root
#print axioms covers_chain
#print axioms covers_value
#print axioms covers_row
#print axioms covers_next
end Encoding
end ArithCheck173
