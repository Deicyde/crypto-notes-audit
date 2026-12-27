/-! Exact semantics of the named-input construction in note 175.
Run extract.py to prepend the definitions from the source revision. -/
namespace Shared175

open ProofSystems ParityInterpolation

variable {V : Type} [DecidableEq V] {x : List (V × Bool)}
  {a : V → Bool} {Φ A B : CNF V} {rest : List V}
  {lines : List (LinearClause V)} {b : Bool}

def First (x : List (V × Bool)) (a : V → Bool) : Prop :=
  ∀ v ∈ x.map Prod.fst, a v = (x.map Prod.snd).getD ((x.map Prod.fst).idxOf v) false

def All (x : List (V × Bool)) (a : V → Bool) : Prop :=
  ∀ l ∈ x, a l.1 = l.2

def Consistent (x : List (V × Bool)) : Prop :=
  ∀ v i j, (v, i) ∈ x → (v, j) ∈ x → i = j

def Listed (Φ : CNF V) (names : List V) : Prop :=
  ∀ C ∈ Φ, ∀ l ∈ C, l.1 ∈ names

theorem lookup {v : V} {vs : List V} (h : v ∈ vs) : vs[vs.idxOf v]? = some v := by
  induction vs with
  | nil => simp at h
  | cons w ws ih =>
    by_cases hw : w = v
    · subst w; simp
    · simp only [List.idxOf_cons, beq_iff_eq, hw, ite_false, List.getElem?_cons_succ]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm hw))

theorem first_mem {v : V} (h : v ∈ x.map Prod.fst) :
    (v, (x.map Prod.snd).getD ((x.map Prod.fst).idxOf v) false) ∈ x := by
  have e := lookup h
  rw [List.getElem?_map] at e
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases k : x[(x.map Prod.fst).idxOf v]? with
  | none => simp [k] at e
  | some pair =>
    obtain ⟨w, bit⟩ := pair
    have eq : w = v := by simpa [k] using e
    rw [← eq]
    simpa using List.mem_of_getElem? k

theorem all_iff : All x a ↔ Consistent x ∧ First x a := by
  constructor
  · intro h
    refine ⟨fun v i j hi hj => (h _ hi).symm.trans (h _ hj), fun v hv => ?_⟩
    exact h _ (first_mem hv)
  · rintro ⟨consistent, first⟩ ⟨v, i⟩ hv
    have occurs : v ∈ x.map Prod.fst := List.mem_map.mpr ⟨(v,i), hv, rfl⟩
    exact (first v occurs).trans (consistent v _ i (first_mem occurs) hv)

theorem linear (names : List V) (y : ℕ → Bool) (F : CNF V) :
    (∀ C ∈ F.toLinear.map (renumber names), C.Holds y) ↔
    F.Holds (fun v => y (names.idxOf v)) := by
  have literal (C : Clause V) :
      (renumber names C.toLinear).Holds y ↔ C.Holds (fun v => y (names.idxOf v)) := by
    constructor
    · rintro ⟨eqn, mem, sat⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
      exact ⟨l, hl, by simpa [parity] using sat⟩
    · rintro ⟨l, hl, sat⟩
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, rfl⟩, ?_⟩
      simpa [parity] using sat
  constructor
  · intro h C hc
    exact (literal C).mp (h _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨C, hc, rfl⟩, rfl⟩))
  · intro h C hc
    obtain ⟨E, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨D, hd, rfl⟩ := List.mem_map.mp he
    exact (literal D).mpr (h D hd)

theorem slots {v : V} (listed : v ∈ x.map Prod.fst ++ rest) (first : First x a) :
    (x.map Prod.snd ++ rest.map a).getD ((x.map Prod.fst ++ rest).idxOf v) false = a v := by
  rw [List.idxOf_append, List.getD_eq_getElem?_getD]
  by_cases h : v ∈ x.map Prod.fst
  · rw [ite_eq_left h, List.getElem?_append_left (by simpa using List.idxOf_lt_length_iff.mpr h)]
    exact (first v h).symm
  · have seen := (List.mem_append.mp listed).resolve_left h
    rw [ite_eq_right h, List.getElem?_append_right (by simp), List.length_map, List.length_map,
        Nat.add_sub_cancel, List.getElem?_map, lookup seen]
    rfl

theorem honest_iff (listed : Listed (if b then A else B) (x.map Prod.fst ++ rest)) :
    (numbered (x.map Prod.fst ++ rest) A B lines (x.map Prod.snd)).Honest b ↔
      ∃ a, First x a ∧ (if b then A else B).Holds a := by
  let names := x.map Prod.fst ++ rest
  have side : (if b then A.toLinear.map (renumber names) else B.toLinear.map (renumber names)) =
      (if b then A else B).toLinear.map (renumber names) := by cases b <;> rfl
  unfold Dispute.Honest Dispute.Extends numbered
  dsimp only
  rw [side]
  constructor
  · rintro ⟨y, ext, sol⟩
    refine ⟨fun v => y (names.idxOf v), ?_, (linear _ _ _).mp sol⟩
    intro v hv
    dsimp only [names]
    rw [List.idxOf_append, ite_eq_left hv]
    exact ext _ (by simpa using List.idxOf_lt_length_iff.mpr hv)
  · rintro ⟨a, first, sol⟩
    refine ⟨fun i => (x.map Prod.snd ++ rest.map a).getD i false, ?_, (linear _ _ _).mpr ?_⟩
    · intro i hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    · intro C hc
      obtain ⟨l, hl, sat⟩ := sol C hc
      exact ⟨l, hl, (slots (listed C hc l hl) first).trans sat⟩

theorem named_iff (listed : Listed (if b then A else B) (x.map Prod.fst ++ rest)) :
    (∃ a, All x a ∧ (if b then A else B).Holds a) ↔
      Consistent x ∧ (numbered (x.map Prod.fst ++ rest) A B lines (x.map Prod.snd)).Honest b := by
  rw [honest_iff listed]
  constructor
  · rintro ⟨a, ha, sat⟩
    obtain ⟨hc, hf⟩ := all_iff.mp ha
    exact ⟨hc, a, hf, sat⟩
  · rintro ⟨hc, a, hf, sat⟩
    exact ⟨a, all_iff.mpr ⟨hc, hf⟩, sat⟩

#print axioms lookup
#print axioms first_mem
#print axioms all_iff
#print axioms linear
#print axioms slots
#print axioms honest_iff
#print axioms named_iff
end Shared175

namespace Shared175
open ProofSystems ParityInterpolation
variable {V : Type} [DecidableEq V] {x : List (V × Bool)}
  {A B : CNF V} {lines : List (LinearClause V)} {b : Bool}

def named (A B : CNF V) (lines : List (LinearClause V)) (x : List (V × Bool)) : Dispute :=
  numbered (x.map Prod.fst ++ (variablesOf A.toLinear ++ variablesOf B.toLinear))
    A B lines (x.map Prod.snd)

omit [DecidableEq V] in
theorem appears {F : CNF V} {C : Clause V} {l : Literal V} (hc : C ∈ F) (hl : l ∈ C) :
    l.1 ∈ variablesOf F.toLinear :=
  List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨C, hc, rfl⟩,
    List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, List.mem_singleton.mpr rfl⟩⟩

omit [DecidableEq V] in
theorem listed (A B : CNF V) (x : List (V × Bool)) (b : Bool) :
    Listed (if b then A else B)
      (x.map Prod.fst ++ (variablesOf A.toLinear ++ variablesOf B.toLinear)) := by
  intro C hc l hl
  apply List.mem_append_right
  cases b
  · exact List.mem_append_right _ (appears hc hl)
  · exact List.mem_append_left _ (appears hc hl)

theorem construction :
    ¬(named A B lines x).Honest b ↔
      ¬∃ a, First x a ∧ (if b then A else B).Holds a :=
  not_congr (honest_iff (listed A B x b))

theorem specification :
    (¬∃ a, All x a ∧ (if b then A else B).Holds a) ↔
      (Consistent x → ¬(named A B lines x).Honest b) := by
  rw [named_iff (lines := lines) (listed A B x b), not_and]
  rfl

theorem direct_linear {F : CNF ℕ} {a : ℕ → Bool} :
    (∀ C ∈ F.toLinear, C.Holds a) ↔ F.Holds a := by
  have literal (C : Clause ℕ) : C.toLinear.Holds a ↔ C.Holds a := by
    constructor
    · rintro ⟨eqn, mem, sat⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp mem
      exact ⟨l, hl, by simpa [parity] using sat⟩
    · rintro ⟨l, hl, sat⟩
      refine ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
      simpa [parity] using sat
  constructor
  · intro h C hc
    exact (literal C).mp (h _ (List.mem_map.mpr ⟨C, hc, rfl⟩))
  · intro h C hc
    obtain ⟨D, hd, rfl⟩ := List.mem_map.mp hc
    exact (literal D).mpr (h D hd)

theorem main_iff {n : ℕ} (X : Fin n → Bool) (F G : CNF ℕ)
    (proof : List (LinearClause ℕ)) (side : Bool) :
    (Dispute.mk F.toLinear G.toLinear proof (List.ofFn X)).Honest side ↔
      SatisfiableAt (if side then F else G) X := by
  have change_side : (if side then F.toLinear else G.toLinear) =
      (if side then F else G).toLinear := by cases side <;> rfl
  unfold Dispute.Honest Dispute.Extends
  dsimp only
  rw [change_side]
  constructor
  · rintro ⟨a, h, sol⟩
    refine ⟨a, fun i => ?_, direct_linear.mp sol⟩
    have hi := h i.val (by simp)
    simpa [List.getD_eq_getElem?_getD, i.isLt] using hi
  · rintro ⟨a, h, sol⟩
    refine ⟨a, ?_, direct_linear.mpr sol⟩
    intro i hi
    rw [List.length_ofFn] at hi
    simpa [List.getD_eq_getElem?_getD, hi] using h ⟨i, hi⟩

#print axioms appears
#print axioms listed
#print axioms construction
#print axioms specification
#print axioms direct_linear
#print axioms main_iff
end Shared175

namespace Shared175
open ProofSystems ParityInterpolation

def atom (s : Bool) : CNF ℕ := [[(0, s)]]
def proof3 : List (LinearClause ℕ) := [[], [([0], true)], [([0], false)]]
def conflict (bit : Bool) : List (ℕ × Bool) := [(0, bit), (0, !bit)]

theorem refutes :
    ParityResolution.Refutation (CNF.toLinear (atom true ++ atom false)) proof3 := by
  constructor
  · refine .cons (premises := [[([0], true)], [([0], false)]])
      (.cons (.cons .nil (.clause (by simp [atom, CNF.toLinear, Clause.toLinear]))
        (by simp)) (.clause (by simp [atom, CNF.toLinear, Clause.toLinear])) (by simp))
      (.implied ?_) (by simp)
    intro a u v
    simp [LinearClause.Holds, parity] at u v
    exact False.elim (Bool.false_ne_true (v.symm.trans u))
  · simp [proof3]

theorem covered (bit : Bool) (v : ℕ) (hv : v ∈ variablesOf (atom true).toLinear) :
    v ∈ (conflict bit).map Prod.fst := by
  simp [atom, CNF.toLinear, Clause.toLinear, variablesOf] at hv
  simp [conflict, hv]

theorem valid (bit : Bool) :
    (named (atom true) (atom false) proof3 (conflict bit)).Valid := by
  cases bit <;> exact ⟨by intro v hv _; change v ∈ [0] at hv; simp at hv; subst v; decide, refutes⟩

theorem any_side (bit side : Bool) :
    ¬∃ a, All (conflict bit) a ∧
      (if side then atom true else atom false).Holds a := by
  rintro ⟨a, h, _⟩
  have impossible := (all_iff.mp h).1 0 bit (!bit) (by simp [conflict]) (by simp [conflict])
  cases bit <;> cases impossible

theorem forced (bit side : Bool) :
    (¬(named (atom true) (atom false) proof3 (conflict bit)).Honest side) ↔ side = !bit := by
  rw [construction]
  have single (a : ℕ → Bool) :
      (if side then atom true else atom false).Holds a ↔ a 0 = side := by
    cases side <;> simp [atom, CNF.Holds, Clause.Holds]
  constructor
  · intro h
    by_cases eq : side = bit
    · exact False.elim (h ⟨fun _ => bit, by simp [First, conflict], (single _).mpr eq.symm⟩)
    · cases bit <;> cases side <;> simp_all
  · rintro h ⟨a, first, sat⟩
    have zero : a 0 = bit := by simpa [conflict] using first 0 (by simp [conflict])
    have impossible := zero.symm.trans (((single a).mp sat).trans h)
    cases bit <;> cases impossible

#print axioms refutes
#print axioms covered
#print axioms valid
#print axioms any_side
#print axioms forced
end Shared175

namespace Shared175
open ProofSystems ParityInterpolation

theorem impossible {V : Type} {F proof : List (LinearClause V)}
    (h : ParityResolution.Refutation F proof) (a : V → Bool)
    (sat : ∀ C ∈ F, C.Holds a) : False := by
  have deriv {ds : List (LinearClause V)} (d : Derivation (ParityResolution.Infers F) ds) :
      ∀ C ∈ ds, C.Holds a := by
    induction d with
    | nil => simp
    | @cons prev premises line earlier inf sub ih =>
      intro C hc
      rcases List.mem_cons.mp hc with rfl | hC
      · cases inf with
        | clause hC => exact sat C hC
        | implied follows => exact follows a (ih _ (sub (by simp))) (ih _ (sub (by simp)))
      · exact ih C hC
  have bad := deriv h.1 [] h.2
  simp [LinearClause.Holds] at bad

theorem agree {a b : ℕ → Bool} {F : List (LinearClause ℕ)}
    (h : ∀ v ∈ variablesOf F, a v = b v) (sat : ∀ C ∈ F, C.Holds a) :
    ∀ C ∈ F, C.Holds b := by
  intro C hc
  obtain ⟨e, he, yes⟩ := sat C hc
  have values (vs : List ℕ) (ok : ∀ v ∈ vs, a v = b v) : parity a vs = parity b vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [parity, parity, ok v (by simp), ih (fun w hw => ok w (List.mem_cons_of_mem _ hw))]
  refine ⟨e, he, (values e.1 ?_).symm.trans yes⟩
  exact fun v hv => h v (List.mem_flatMap.mpr ⟨C, hc, List.mem_flatMap.mpr ⟨e, he, hv⟩⟩)

theorem exclusive (D : Dispute) (valid : D.Valid) :
    ¬(D.Honest true ∧ D.Honest false) := by
  rintro ⟨⟨a, ha, sa⟩, ⟨b, hb, sb⟩⟩
  let c (v : ℕ) := if v ∈ variablesOf D.A then a v else b v
  have left : ∀ C ∈ D.A, C.Holds c :=
    agree (a := a) (fun v hv => by simp [c, hv]) sa
  have right : ∀ C ∈ D.B, C.Holds c := by
    apply agree (a := b) _ sb
    intro v hv
    by_cases h : v ∈ variablesOf D.A
    · simp only [c, ite_eq_left h]
      have i := valid.shared v h hv
      exact (hb v i).trans (ha v i).symm
    · simp [c, h]
  apply impossible valid.refutation c
  intro C hc
  exact (List.mem_append.mp hc).elim (left C) (right C)

#print axioms impossible
#print axioms agree
#print axioms exclusive
end Shared175

namespace Shared175
open ProofSystems ParityInterpolation
variable {V : Type} [DecidableEq V]

theorem extra_answer (A B : CNF V) (proof : List (LinearClause V))
    (x : List (V × Bool)) (side : Bool) :
    ((¬∃ a, All x a ∧ (if side then A else B).Holds a) ∧ (named A B proof x).Honest side) ↔
    (¬Consistent x ∧ ∃ a, First x a ∧ (if side then A else B).Holds a) := by
  rw [specification (lines := proof)]
  unfold named
  rw [honest_iff (listed A B x side)]
  exact ⟨fun ⟨h, sat⟩ => ⟨fun ok => h ok sat, sat⟩,
    fun ⟨bad, sat⟩ => ⟨fun ok => False.elim (bad ok), sat⟩⟩

#print axioms extra_answer
end Shared175
