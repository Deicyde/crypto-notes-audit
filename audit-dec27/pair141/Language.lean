import TractableCSP.LichterPago.Statements
import TractableCSP.Statements

/-! Replace each ordered pair of variables by one pair-valued variable.
    All constraints are binary, including those for the old equations.
    The Taylor identities use the witnesses of Examples.lean, lines 99–103. -/
noncomputable section
namespace TractableCSP.Pair141
open LichterPago Finset

variable {p n d : ℕ}

abbrev Tag (p : ℕ) := Fin 2 ⊕ Equation p
abbrev Pair (p : ℕ) := ZMod p × ZMod p
abbrev Node (n : ℕ) := Fin n × Fin n

def unpack (x : Fin 2 → Pair p) : Fin 3 → ZMod p := ![(x 0).1, (x 0).2, (x 1).1]

def relation : Tag p → Set (Fin 2 → Pair p)
  | .inl i => {x | (if i = 0 then (x 0).1 else (x 0).2) = (x 1).1}
  | .inr e => {x | Holds e (unpack x)}

theorem affine (e : Equation p) (x y z : Fin 3 → ZMod p) (hx : Holds e x)
    (hy : Holds e y) (hz : Holds e z) : Holds e fun j => x j - y j + z j := by
  unfold Holds at *
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, hx, hy, hz, sub_self, zero_add]

theorem preserves (r : Tag p) (t : Fin 3 → Fin 2 → Pair p)
    (ok : ∀ i, t i ∈ relation r) :
    (fun j => t 0 j - t 1 j + t 2 j) ∈ relation r := by
  cases r with
  | inl i =>
    fin_cases i
    · change ∀ i, (t i 0).1 = (t i 1).1 at ok
      change (t 0 0).1 - (t 1 0).1 + (t 2 0).1 = (t 0 1).1 - (t 1 1).1 + (t 2 1).1
      rw [ok,ok,ok]
    · change ∀ i, (t i 0).2 = (t i 1).1 at ok
      change (t 0 0).2 - (t 1 0).2 + (t 2 0).2 = (t 0 1).1 - (t 1 1).1 + (t 2 1).1
      rw [ok,ok,ok]
  | inr e =>
    change Holds e (unpack fun j => t 0 j - t 1 j + t 2 j)
    have eq : (unpack fun j => t 0 j - t 1 j + t 2 j) =
        fun j => unpack (t 0) j - unpack (t 1) j + unpack (t 2) j := by
      funext j
      fin_cases j <;> rfl
    rw [eq]
    exact affine e _ _ _ (ok 0) (ok 1) (ok 2)

variable [Fact p.Prime]

def number (p : ℕ) [Fact p.Prime] := Fintype.equivFin (Tag p)

def lang (p : ℕ) [Fact p.Prime] : ConstraintLanguage (ZMod p × ZMod p) where
  size := Fintype.card (Tag p)
  arity _ := 2
  rel i := relation ((number p).symm i)

theorem within (bound : p ^ 2 ≤ d) : TractableWithin d 2 (lang p) := by
  refine ⟨?_, fun _ => le_rfl, 3, fun x => x 0 - x 1 + x 2, ?_, by decide, fun i => ?_⟩
  · simpa only [Fintype.card_prod, ZMod.card, pow_two] using bound
  · intro i t ok
    exact preserves ((number p).symm i) t ok
  · fin_cases i
    · exact ⟨![true,true,false], ![false,true,true], rfl, rfl, by simp⟩
    · exact ⟨![false,true,true], fun _ => false, rfl, rfl, by simp⟩
    · exact ⟨![false,true,true], ![true,true,false], rfl, rfl, by simp⟩

def edge (r : Tag p) (u v : Node n) : Constraint (lang p) (Node n) :=
  ⟨number p r, ![u,v]⟩

def left (p : ℕ) [Fact p.Prime] (u : Node n) : Constraint (lang p) (Node n) :=
  edge (.inl 0) u (u.1,u.1)

def right (p : ℕ) [Fact p.Prime] (u : Node n) : Constraint (lang p) (Node n) :=
  edge (.inl 1) u (u.2,u.2)

def row (e : Equation p × (Fin 3 → Fin n)) : Constraint (lang p) (Node n) :=
  edge (.inr e.1) (e.2 0,e.2 1) (e.2 2,e.2 2)

def encode (X : System p n) : Instance (lang p) (Fin n × Fin n) :=
  (univ : Finset (Node n)).toList.map (left p) ++
  (univ : Finset (Node n)).toList.map (right p) ++ X.map row

theorem edge_iff (s : Node n → Pair p) (r : Tag p) (u v : Node n) :
    (fun j => s ((edge r u v).2 j)) ∈ (lang p).rel (edge r u v).1 ↔ ![s u,s v] ∈ relation r := by
  change (fun j : Fin 2 => s (![u,v] j)) ∈ relation ((number p).symm (number p r)) ↔ _
  rw [Equiv.symm_apply_apply]
  have h : (fun j : Fin 2 => s (![u,v] j)) = ![s u,s v] := by
    funext j
    fin_cases j <;> rfl
  rw [h]

theorem left_iff (s : Node n → Pair p) (u : Node n) :
    (fun j => s ((left p u).2 j)) ∈ (lang p).rel (left p u).1 ↔
      (s u).1 = (s (u.1,u.1)).1 :=
  edge_iff s (.inl 0) u (u.1,u.1)

theorem right_iff (s : Node n → Pair p) (u : Node n) :
    (fun j => s ((right p u).2 j)) ∈ (lang p).rel (right p u).1 ↔
      (s u).2 = (s (u.2,u.2)).1 :=
  edge_iff s (.inl 1) u (u.2,u.2)

theorem row_iff (s : Node n → Pair p) (e : Equation p × (Fin 3 → Fin n)) :
    (fun j => s ((row e).2 j)) ∈ (lang p).rel (row e).1 ↔
      Holds e.1 ![(s (e.2 0,e.2 1)).1,(s (e.2 0,e.2 1)).2,(s (e.2 2,e.2 2)).1] :=
  edge_iff s (.inr e.1) (e.2 0,e.2 1) (e.2 2,e.2 2)

omit [Fact p.Prime] in
theorem triple (s : Fin n → ZMod p) (v : Fin 3 → Fin n) :
    (![s (v 0),s (v 1),s (v 2)] : Fin 3 → ZMod p) = fun j => s (v j) := by
  funext j
  fin_cases j <;> rfl

theorem decode (X : System p n) : HasSolution (encode X) → Solvable X := by
  rintro ⟨z,hz⟩
  let s := fun i => (z (i,i)).1
  have first (u : Node n) : (z u).1 = s u.1 :=
    (left_iff z u).mp (hz _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨u,by simp,rfl⟩))))
  have second (u : Node n) : (z u).2 = s u.2 :=
    (right_iff z u).mp (hz _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨u,by simp,rfl⟩))))
  refine ⟨s,fun e he => ?_⟩
  have h := (row_iff z e).mp (hz _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩)))
  rw [first (e.2 0,e.2 1), second (e.2 0,e.2 1)] at h
  change Holds e.1 ![s (e.2 0),s (e.2 1),s (e.2 2)] at h
  rwa [triple] at h

theorem valid (X : System p n) (s : Fin n → ZMod p) (U : Finset (Fin n × Fin n)) (T : Finset (Fin n))
    (cover : ∀ v ∈ U, v.1 ∈ T ∧ v.2 ∈ T)
    (solves : ∀ e ∈ X, (∀ j, e.2 j ∈ T) → Holds e.1 fun j => s (e.2 j)) :
    ∀ c ∈ encode X, (∀ j, c.2 j ∈ U) → (fun j => (s (c.2 j).1, s (c.2 j).2)) ∈ (lang p).rel c.1 := by
  let z := fun v : Node n => (s v.1,s v.2)
  intro c hc inside
  simp only [encode,List.mem_append,List.mem_map] at hc
  rcases hc with (⟨v,_,rfl⟩ | ⟨v,_,rfl⟩) | ⟨e,he,rfl⟩
  · exact (left_iff z v).mpr rfl
  · exact (right_iff z v).mpr rfl
  · apply (row_iff z e).mpr
    have a : (e.2 0,e.2 1) ∈ U := inside (0 : Fin 2)
    have b : (e.2 2,e.2 2) ∈ U := inside (1 : Fin 2)
    change Holds e.1 ![s (e.2 0),s (e.2 1),s (e.2 2)]
    rw [triple]
    apply solves e he
    intro j
    fin_cases j
    · exact (cover _ a).1
    · exact (cover _ a).2
    · exact (cover _ b).1

end TractableCSP.Pair141

#print axioms TractableCSP.Pair141.preserves
#print axioms TractableCSP.Pair141.within
#print axioms TractableCSP.Pair141.edge_iff
#print axioms TractableCSP.Pair141.decode
#print axioms TractableCSP.Pair141.valid
