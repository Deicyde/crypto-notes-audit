import DepthHierarchy.Formulas.Lift

/-! Count the entire native variable type, including unused colors,
by assigning each variable its own clause index. The assigned clause
need not contain the variable. -/
namespace Trim173
open DepthHierarchy DepthHierarchy.Lift
variable {A : ThreeCNF} {q K : ℕ}

namespace Budget

def pack (hq : 0 < q) (hK : 2 ≤ K) : Var A q K → Lift.Clause A q K
  | .color .root r w => .root r w
  | .color (.ofVar y) r w => .somePartner (.toVar y) w true r .last
  | .color (.ofClause c) r w => .somePartner (.toClause c 0) w true r .last
  | .color (.inner ch i) r w =>
    if h : i.val < q then .sameColor ch ⟨i.val, h⟩ r r w false
    else .somePartner ch w false r .last
  | .value y r => .onePartner (.toVar y) ⟨0, hq⟩ true r
      ⟨0, by omega⟩ ⟨1, hK⟩ (fun e => Nat.zero_ne_one (congrArg Fin.val e))
  | .carried c j i r => .sameValue c j i r r true
  | .matched ch i r s => .sameColor ch i r s ⟨0, hq⟩ true
  | .aux ch i b r s => .somePartner ch i b r (Fin.cases .first Piece.step s)

def unpack : Lift.Clause A q K → Option (Var A q K)
  | .root r w => some (.color .root r w)
  | .somePartner ch i b r .first => some (.aux ch i b r 0)
  | .somePartner ch i b r (.step j) => some (.aux ch i b r j.succ)
  | .somePartner (.toVar y) w true r .last => some (.color (.ofVar y) r w)
  | .somePartner (.toClause c _) w true r .last => some (.color (.ofClause c) r w)
  | .somePartner ch w false r .last => some (.color (.inner ch (Fin.last q)) r w)
  | .onePartner (.toVar y) _ _ r _ _ _ => some (.value y r)
  | .onePartner (.toClause _ _) _ _ _ _ _ _ => none
  | .sameColor ch i r _ w false => some (.color (.inner ch i.castSucc) r w)
  | .sameColor ch i r s _ true => some (.matched ch i r s)
  | .sameValue c j i r _ _ => some (.carried c j i r)
  | .row _ _ => none

theorem unpack_pack (hq : 0 < q) (hK : 2 ≤ K) (x : Var A q K) :
    unpack (pack hq hK x) = some x := by
  cases x with
  | color T r w =>
    cases T with
    | root | ofVar | ofClause => rfl
    | inner ch i =>
      rw [pack]
      split
      · rfl
      · have last : Fin.last q = i := Fin.ext (by rw [Fin.val_last]; omega)
        rw [unpack, last]
  | value | carried | matched => rfl
  | aux ch i b r s => cases s using Fin.cases <;> rfl

theorem injective (A : ThreeCNF) (hq : 0 < q) (hK : 2 ≤ K) :
    Function.Injective (pack (A := A) hq hK) := by
  intro x y eq
  apply Option.some.inj
  rw [← unpack_pack hq hK x, ← unpack_pack hq hK y, eq]

end Budget

theorem var_le_clause (A : ThreeCNF) (q K : ℕ) (hq : 0 < q) (hK : 2 ≤ K) :
    Nat.card (Lift.Var A q K) ≤ Nat.card (Lift.Clause A q K) :=
  Nat.card_le_card_of_injective _ (Budget.injective A hq hK)

#print axioms Budget.unpack_pack
#print axioms Budget.injective
#print axioms var_le_clause
end Trim173
