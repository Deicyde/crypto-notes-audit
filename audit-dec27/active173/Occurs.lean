import TrimArith

/- When every old variable occurs, every retained variable of a lift
with a positive number of links also occurs. -/
namespace Active173
open DepthHierarchy DepthHierarchy.Lift

def Complete (A : ThreeCNF) : Prop :=
  ∀ v : A.Var, ∃ (c : A.Clause) (j : Fin 3), (A.lit c j).1 = v

theorem base_complete (a : ℕ) [NeZero a] : Complete (OP a) := by
  intro v
  change OP.Var a at v
  cases v with
  | precedes x y => exact ⟨OP.Clause.transitive x y y, 0, rfl⟩
  | aux y j =>
    cases j using Fin.cases with
    | zero => exact ⟨OP.Clause.notMinimal y .first, 0, rfl⟩
    | succ i => exact ⟨OP.Clause.notMinimal y (.step i), 2, rfl⟩

theorem kept_occurs {A : ThreeCNF} {q K : ℕ} [NeZero q] (h : Complete A)
    (v : Var A q K) (ok : Trim173.keep v) :
    ∃ (c : Lift.Clause A q K) (j : Fin 3), (Lift.lit c j).1 = v := by
  cases v with
  | color t r w =>
    cases t with
    | root => exact ⟨.root r w, 0, rfl⟩
    | ofVar y =>
      obtain ⟨c, j, rfl⟩ := h y
      exact ⟨.sameColor (.toClause c j) 0 r r w true, 1, rfl⟩
    | ofClause c =>
      have pos : q ≠ 0 := NeZero.ne q
      let i : Fin q := ⟨q - 1, by omega⟩
      refine ⟨.sameColor (.toClause c 0) i r r w true, 2, ?_⟩
      change Var.color ((Chain.toClause c 0).table i.succ) r w = _
      have endpt : i.succ.val = q := by change q - 1 + 1 = q; omega
      rw [Chain.table, endpt, ite_eq_right pos, ite_eq_left rfl, Chain.target]
    | inner ch j =>
      change 0 < j.val ∧ j.val < q at ok
      let i : Fin q := ⟨j.val, ok.2⟩
      refine ⟨.sameColor ch i r r w true, 1, ?_⟩
      change Var.color (ch.table i.castSucc) r w = _
      have eq : i.castSucc = j := Fin.ext rfl
      simp only [eq, Chain.table, ite_eq_right ok.1.ne', ite_eq_right ok.2.ne]
  | value y r =>
    obtain ⟨c, j, rfl⟩ := h y
    exact ⟨.sameValue c j 0 r r true, 1, rfl⟩
  | carried c j i r =>
    refine ⟨.sameValue c j i r r true, 2, ?_⟩
    change (holds c j i.succ r true).1 = _
    simp only [holds, Fin.cases_succ]
  | matched ch i r s => exact ⟨.sameColor ch i r s 0 true, 0, rfl⟩
  | aux ch i b r j =>
    cases j using Fin.cases with
    | zero => exact ⟨.somePartner ch i b r .first, 0, rfl⟩
    | succ s => exact ⟨.somePartner ch i b r (.step s), 2, rfl⟩

theorem lift_complete {A : ThreeCNF} (a : ℕ) [NeZero a] (h : Complete A) :
    Complete (Trim173.trimmed a a A) := by
  rintro ⟨v, ok⟩
  obtain ⟨c, j, hit⟩ := kept_occurs h v ok
  exact ⟨c, j, Subtype.ext hit⟩

#print axioms base_complete
#print axioms kept_occurs
#print axioms lift_complete
end Active173
