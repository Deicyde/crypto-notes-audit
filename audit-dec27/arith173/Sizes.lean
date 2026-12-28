import TrimArith

/-! Exact numbers of native indices, before any numbering or enumeration.
The two potential partners are ordered and must be distinct. -/
namespace ArithCheck173
open DepthHierarchy DepthHierarchy.Lift

namespace Counts

def pieces (a : ℕ) : Piece a ≃ Unit ⊕ Fin a ⊕ Unit where
  toFun
    | .first => .inl ()
    | .step i => .inr (.inl i)
    | .last => .inr (.inr ())
  invFun
    | .inl _ => .first
    | .inr (.inl i) => .step i
    | .inr (.inr _) => .last
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (x | y | z) <;> rfl

theorem piece_count (a : ℕ) : Nat.card (Piece a) = a+2 := by
  rw [Nat.card_congr (pieces a)]
  simp only [Nat.card_sum, Nat.card_fin, show Nat.card Unit = 1 from Nat.card_unique]
  omega

def orderVars (a : ℕ) : OP.Var a ≃ (Fin a × Fin a) ⊕ (Fin a × Fin (a+1)) where
  toFun
    | .precedes x y => .inl (x,y)
    | .aux y j => .inr (y,j)
  invFun
    | .inl (x,y) => .precedes x y
    | .inr (y,j) => .aux y j
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (⟨x,y⟩ | ⟨y,j⟩) <;> rfl

def orderClauses (a : ℕ) :
    OP.Clause a ≃ Fin a ⊕ (Fin a × Fin a × Fin a) ⊕ (Fin a × Piece a) where
  toFun
    | .irreflexive x => .inl x
    | .transitive x y z => .inr (.inl (x,y,z))
    | .notMinimal y p => .inr (.inr (y,p))
  invFun
    | .inl x => .irreflexive x
    | .inr (.inl (x,y,z)) => .transitive x y z
    | .inr (.inr (y,p)) => .notMinimal y p
  left_inv := by intro c; cases c <;> rfl
  right_inv := by rintro (x | ⟨x,y,z⟩ | ⟨y,p⟩) <;> rfl

def chains (A : ThreeCNF) : Chain A ≃ A.Var ⊕ (A.Clause × Fin 3) where
  toFun
    | .toVar y => .inl y
    | .toClause c j => .inr (c,j)
  invFun
    | .inl y => .toVar y
    | .inr (c,j) => .toClause c j
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (y | ⟨c,j⟩) <;> rfl

theorem chain_count (A : ThreeCNF) : Nat.card (Chain A) = Nat.card A.Var + 3*Nat.card A.Clause := by
  rw [Nat.card_congr (chains A), Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.mul_comm]

abbrev Distinct (K : ℕ) := Σ s : Fin K, {t : Fin K // s ≠ t}

theorem pair_count (K : ℕ) : Nat.card (Distinct K) = K*(K-1) := by
  have one (s : Fin K) : Fintype.card {t : Fin K // s ≠ t} = K-1 := by
    change Fintype.card {t : Fin K // ¬ s = t} = _
    rw [Fintype.card_subtype_compl (fun t => s = t), Fintype.card_subtype_eq', Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [one]

abbrev Blocks (A : ThreeCNF) (q K : ℕ) :=
  (Fin K × Fin q) ⊕
  (Chain A × Fin q × Bool × Fin K × Piece K) ⊕
  (Chain A × Fin q × Bool × Fin K × Distinct K) ⊕
  (Chain A × Fin q × Fin K × Fin K × Fin q × Bool) ⊕
  (A.Clause × Fin 3 × Fin q × Fin K × Fin K × Bool) ⊕
  (A.Clause × Fin K)

def blocks (A : ThreeCNF) (q K : ℕ) : Lift.Clause A q K ≃ Blocks A q K where
  toFun
    | .root r w => .inl (r,w)
    | .somePartner ch i b r p => .inr (.inl (ch,i,b,r,p))
    | .onePartner ch i b r s t h => .inr (.inr (.inl (ch,i,b,r,⟨s,t,h⟩)))
    | .sameColor ch i r s w b => .inr (.inr (.inr (.inl (ch,i,r,s,w,b))))
    | .sameValue c j i r s b => .inr (.inr (.inr (.inr (.inl (c,j,i,r,s,b)))))
    | .row c r => .inr (.inr (.inr (.inr (.inr (c,r)))))
  invFun
    | .inl (r,w) => .root r w
    | .inr (.inl (ch,i,b,r,p)) => .somePartner ch i b r p
    | .inr (.inr (.inl (ch,i,b,r,⟨s,t,h⟩))) => .onePartner ch i b r s t h
    | .inr (.inr (.inr (.inl (ch,i,r,s,w,b)))) => .sameColor ch i r s w b
    | .inr (.inr (.inr (.inr (.inl (c,j,i,r,s,b))))) => .sameValue c j i r s b
    | .inr (.inr (.inr (.inr (.inr (c,r))))) => .row c r
  left_inv := by intro c; cases c <;> rfl
  right_inv := by
    rintro (⟨r,w⟩ | ⟨ch,i,b,r,p⟩ | ⟨ch,i,b,r,s,t,h⟩ | ⟨ch,i,r,s,w,b⟩ |
      ⟨c,j,i,r,s,b⟩ | ⟨c,r⟩) <;> rfl

end Counts

theorem op_vars (a : ℕ) : Nat.card (OP a).Var = a*a + a*(a+1) := by
  change Nat.card (OP.Var a) = _
  rw [Nat.card_congr (Counts.orderVars a)]
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin]

theorem op_clauses (a : ℕ) : Nat.card (OP a).Clause = a + a*a*a + a*(a+2) := by
  change Nat.card (OP.Clause a) = _
  rw [Nat.card_congr (Counts.orderClauses a)]
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, Counts.piece_count, Nat.mul_assoc, Nat.add_assoc]

theorem lift_clauses (A : ThreeCNF) (q K : ℕ) :
    Nat.card (Lift.Clause A q K) = K*q +
      (Nat.card A.Var + 3*Nat.card A.Clause)*q*2*K*(K+2) +
      (Nat.card A.Var + 3*Nat.card A.Clause)*q*2*K*K*(K-1) +
      (Nat.card A.Var + 3*Nat.card A.Clause)*q*K*K*q*2 +
      Nat.card A.Clause*3*q*K*K*2 + Nat.card A.Clause*K := by
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  rw [Nat.card_congr (Counts.blocks A q K)]
  unfold Counts.Blocks
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, Counts.piece_count, Counts.chain_count,
    Counts.pair_count, hb, Nat.mul_assoc, Nat.add_assoc]

#print axioms Counts.piece_count
#print axioms Counts.chain_count
#print axioms Counts.pair_count
#print axioms op_vars
#print axioms op_clauses
#print axioms lift_clauses
end ArithCheck173
