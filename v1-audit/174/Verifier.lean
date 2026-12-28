import Shared.ProofSystems.ParityResolution
import Std

open ProofSystems
namespace LineCheck

abbrev Row := LinearEquation Nat
abbrev Rows := List Row
abbrev Point := Nat → Bool

def toggle (i : Nat) (r : List Nat) := if i ∈ r then r.erase i else i :: r
def add (a b : List Nat) := a.foldr toggle b

theorem parity_erase (x : Point) (i : Nat) (r : List Nat) (h : i ∈ r) :
    parity x (r.erase i) = (x i ^^ parity x r) := by
  induction r with
  | nil => simp at h
  | cons j r ih =>
    by_cases e : j = i
    · subst j
      simp [parity]
    · rw [List.erase_cons_tail (by simpa using e), parity, ih (by simpa [Ne.symm e] using h), parity]
      cases x i <;> cases x j <;> cases parity x r <;> rfl

theorem parity_toggle (x : Point) (i : Nat) (r : List Nat) :
    parity x (toggle i r) = (x i ^^ parity x r) := by
  unfold toggle
  split
  · exact parity_erase x i r (by assumption)
  · rfl

theorem parity_add (x : Point) (a b : List Nat) :
    parity x (add a b) = (parity x a ^^ parity x b) := by
  induction a with
  | nil => simp [add, parity]
  | cons i r ih =>
    change parity x (toggle i (add r b)) = _
    rw [parity_toggle, ih, parity, Bool.xor_assoc]

def column (v : Nat) (e : Row) := parity (fun i => i == v) e.1
def errorBit (x : Point) (e : Row) := parity x e.1 ^^ e.2
def solves (x : Point) (E : Rows) := ∀ e ∈ E, errorBit x e = false
def adjust (x : Point) (v : Nat) (b : Bool) : Point := fun i => x i ^^ ((i == v) && b)

theorem adjusted (x : Point) (v : Nat) (b : Bool) (e : Row) :
    errorBit (adjust x v b) e = (errorBit x e ^^ (column v e && b)) := by
  have aux (r : List Nat) : parity (adjust x v b) r =
      (parity x r ^^ (parity (fun i => i == v) r && b)) := by
    induction r with
    | nil => simp [parity]
    | cons i r ih =>
      rw [parity, ih, parity, parity]
      unfold adjust
      cases x i <;> cases (i == v) <;> cases parity x r <;>
        cases parity (fun j => j == v) r <;> cases b <;> rfl
  unfold errorBit column
  rw [aux]
  cases parity x e.1 <;> cases parity (fun i => i == v) e.1 <;> cases e.2 <;> cases b <;> rfl

def cancel (v : Nat) (p e : Row) : Row :=
  if column v e then (add p.1 e.1, p.2 ^^ e.2) else e

theorem cancel_spec (x : Point) (v : Nat) (p e : Row) :
    errorBit x (cancel v p e) = errorBit (adjust x v (errorBit x p)) e := by
  rw [adjusted]
  unfold cancel
  split
  next h =>
    rw [h]
    simp only [errorBit, parity_add]
    cases parity x p.1 <;> cases parity x e.1 <;> cases p.2 <;> cases e.2 <;> rfl
  next h => simp [Bool.eq_false_iff.mpr h]

def step (v : Nat) (E : Rows) : Rows :=
  match E.find? (column v) with
  | none => E
  | some p => E.map (cancel v p)

theorem step_spec (v : Nat) (E : Rows) (x : Point) :
    solves x (step v E) ↔ ∃ b, solves (adjust x v b) E := by
  unfold step
  split
  next h =>
    constructor
    · intro ok
      refine ⟨false, fun e m => ?_⟩
      simp [adjusted, ok e m]
    · rintro ⟨b,ok⟩ e m
      have zero := Bool.eq_false_iff.mpr (List.find?_eq_none.mp h e m)
      simpa [adjusted, zero] using ok e m
  next p h =>
    have eql : solves x (E.map (cancel v p)) ↔ solves (adjust x v (errorBit x p)) E := by
      unfold solves
      simp only [List.forall_mem_map, cancel_spec]
    rw [eql]
    constructor
    · exact fun ok => ⟨_,ok⟩
    · rintro ⟨b,ok⟩
      have hp := ok p (List.mem_of_find?_eq_some h)
      have eq : errorBit x p = b := by
        rw [adjusted, List.find?_some h] at hp
        cases he : errorBit x p <;> cases hb : b <;> simp_all
      rw [eq]
      exact ok

def test : List Nat → Rows → Bool
  | [], E => E.all (fun e => !(errorBit (fun _ => false) e))
  | v :: vs, E => test vs (step v E)

def supported (vs : List Nat) (x : Point) := ∀ i, i ∉ vs → x i = false

theorem test_spec (vs : List Nat) (E : Rows) :
    test vs E = true ↔ ∃ x, supported vs x ∧ solves x E := by
  induction vs generalizing E with
  | nil =>
    simp only [test, List.all_eq_true, Bool.not_eq_true']
    constructor
    · exact fun h => ⟨_,fun _ _ => rfl,h⟩
    · rintro ⟨x,h,ok⟩
      have hx : x = (fun _ => false) := funext fun i => h i (by simp)
      subst x
      exact ok
  | cons v vs ih =>
    rw [test, ih]
    constructor
    · rintro ⟨x,h,ok⟩
      obtain ⟨b,answer⟩ := (step_spec v E x).mp ok
      refine ⟨_,?_,answer⟩
      intro i absent
      simp only [List.mem_cons, not_or] at absent
      simp [adjust, absent.1, h i absent.2]
    · rintro ⟨x,h,ok⟩
      refine ⟨adjust x v (x v),?_,(step_spec v E _).mpr ⟨x v, ?_⟩⟩
      · intro i absent
        by_cases iv : i = v
        · subst i
          simp [adjust]
        · simp [adjust, iv, h i (by simp [iv,absent])]
      · have eq : adjust (adjust x v (x v)) v (x v) = x := by
          funext i
          simp [adjust]
        rw [eq]
        exact ok

def feasible (E : Rows) := test (E.map Prod.fst).flatten E

theorem feasible_spec (E : Rows) : feasible E = true ↔ ∃ x, solves x E := by
  rw [feasible, test_spec]
  constructor
  · exact fun ⟨x,_,ok⟩ => ⟨x,ok⟩
  · rintro ⟨x,ok⟩
    let vs := (E.map Prod.fst).flatten
    let y : Point := fun i => if i ∈ vs then x i else false
    have agree (r : List Nat) (sub : ∀ i ∈ r, i ∈ vs) : parity y r = parity x r := by
      induction r with
      | nil => rfl
      | cons i r ih =>
        rw [parity,parity,ih (fun j m => sub j (by simp [m]))]
        simp [y,sub i (by simp)]
    refine ⟨y,fun i h => by simp only [y, show i ∉ vs from h, ↓reduceIte],fun e m => ?_⟩
    unfold errorBit
    rw [agree e.1 (fun _ a => List.mem_flatten_of_mem (List.mem_map_of_mem m) a)]
    exact ok e m


def opposite (e : Row) : Row := (e.1,!e.2)

theorem satisfied (x : Point) (e : Row) : errorBit x e = false ↔ parity x e.1 = e.2 := by
  unfold errorBit
  cases parity x e.1 <;> cases e.2 <;> decide

theorem flipped (x : Point) (e : Row) : errorBit x (opposite e) = false ↔ parity x e.1 ≠ e.2 := by
  simp only [satisfied, opposite]
  cases parity x e.1 <;> cases e.2 <;> decide

def witness (A B C : Rows) :=
  A.any fun a => B.any fun b => feasible (a :: b :: C.map opposite)

theorem witness_spec (A B C : Rows) :
    witness A B C = true ↔ ∃ x, LinearClause.Holds A x ∧ LinearClause.Holds B x ∧
      ¬LinearClause.Holds C x := by
  simp only [witness, List.any_eq_true, feasible_spec]
  constructor
  · rintro ⟨a,ma,b,mb,x,h⟩
    refine ⟨x,⟨a,ma,(satisfied x a).mp (h a (by simp))⟩,
      ⟨b,mb,(satisfied x b).mp (h b (by simp))⟩,?_⟩
    rintro ⟨c,mc,yes⟩
    exact (flipped x c).mp (h _ (.tail _ (.tail _ (List.mem_map_of_mem mc)))) yes
  · rintro ⟨x,⟨a,ma,ha⟩,⟨b,mb,hb⟩,no⟩
    refine ⟨a,ma,b,mb,x,?_⟩
    intro e m
    simp only [List.mem_cons,List.mem_map] at m
    rcases m with rfl | rfl | ⟨c,mc,rfl⟩
    · exact (satisfied _ _).mpr ha
    · exact (satisfied _ _).mpr hb
    · exact (flipped _ _).mpr fun yes => no ⟨c,mc,yes⟩

def follows (A B C : Rows) := !(witness A B C)

theorem follows_spec (A B C : Rows) :
    follows A B C = true ↔ ∀ x, LinearClause.Holds A x → LinearClause.Holds B x →
      LinearClause.Holds C x := by
  rw [follows, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, witness_spec]
  constructor
  · intro h x a b
    exact Classical.byContradiction fun no => h ⟨x,a,b,no⟩
  · exact fun h ⟨x,a,b,no⟩ => no (h x a b)

def valid (F : List Rows) : List Rows → Bool
  | [] => true
  | C :: L => valid F L && (F.contains C || L.any fun A => L.any fun B => follows A B C)

theorem valid_spec (F L : List Rows) :
    valid F L = true ↔ Derivation (ParityResolution.Infers F) L := by
  induction L with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons C L ih =>
    simp only [valid, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      List.any_eq_true, follows_spec, ih]
    constructor
    · rintro ⟨earlier, given | ⟨A,mA,B,mB,rule⟩⟩
      · exact earlier.cons (.clause given) (by simp)
      · exact earlier.cons (.implied (A := A) (B := B) rule) (by simp [mA,mB])
    · rintro (_ | ⟨earlier,rule,subset⟩)
      refine ⟨earlier,?_⟩
      cases rule with
      | clause m => exact .inl m
      | @implied A B _ h => exact .inr ⟨A,subset (by simp),B,subset (by simp),h⟩

def verify (F L : List Rows) := valid F L && L.contains []

theorem verify_spec (F L : List Rows) :
    verify F L = true ↔ ParityResolution.Refutation F L := by
  simp only [verify, Bool.and_eq_true, valid_spec, List.contains_iff_mem, ParityResolution.Refutation]

theorem refutations (Φ : CNF Nat) (L : List Rows) :
    verify Φ.toLinear L = true ↔ ParityResolution.Refutation Φ.toLinear L :=
  verify_spec _ _

#print axioms step_spec
#print axioms feasible_spec
#print axioms witness_spec
#print axioms follows_spec
#print axioms valid_spec
#print axioms verify_spec
#print axioms refutations

end LineCheck

namespace LineCheck

/-- A compact bound on the variable lists, even for rows containing repeated names. -/
def bounded (vs r : List Nat) := ∀ i, r.count i ≤ vs.count i

theorem row_length {vs r : List Nat} (h : bounded vs r) : r.length ≤ vs.length := by
  induction r generalizing vs with
  | nil => simp
  | cons i r ih =>
    have pos : 0 < vs.count i := Nat.lt_of_lt_of_le (by simp) (h i)
    have sub : bounded (vs.erase i) r := by
      intro j
      have hh := h j
      by_cases eq : j = i
      · subst j
        simp only [List.count_erase_self]
        simp only [List.count_cons_self] at hh
        omega
      · rw [List.count_erase_of_ne eq]
        simpa only [List.count_cons_of_ne (Ne.symm eq)] using hh
    have bound := ih sub
    have here := List.count_pos_iff.mp pos
    rw [List.length_erase_of_mem here] at bound
    have l := List.count_le_length (l := vs) (a := i)
    simp only [List.length_cons]
    omega

theorem bound_toggle {vs r : List Nat} {i : Nat} (hi : i ∈ vs) (h : bounded vs r) :
    bounded vs (toggle i r) := by
  intro j
  have old := h j
  unfold toggle
  split
  next _ =>
    by_cases eq : j = i
    · subst j
      rw [List.count_erase_self]
      omega
    · rw [List.count_erase_of_ne eq]; exact old
  next absent =>
    by_cases eq : j = i
    · subst j
      simp only [List.count_cons_self,List.count_eq_zero_of_not_mem absent]
      exact List.count_pos_iff.mpr hi
    · simpa only [List.count_cons_of_ne (Ne.symm eq)] using old

theorem bound_add {vs p r : List Nat} (hp : bounded vs p) (hr : bounded vs r) :
    bounded vs (add p r) := by
  have sub (i) (m : i ∈ p) := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr m) (hp i))
  clear hp
  induction p with
  | nil => exact hr
  | cons i p ih =>
    exact bound_toggle (sub i (by simp)) (ih (fun j m => sub j (by simp [m])))

def within (vs : List Nat) (E : Rows) := ∀ e ∈ E, bounded vs e.1

theorem start_bound (E : Rows) : within (E.map Prod.fst).flatten E := by
  induction E with
  | nil => simp [within]
  | cons a E ih =>
    intro e m i
    simp only [List.map_cons,List.flatten_cons,List.count_append]
    rcases List.mem_cons.mp m with eq | tail
    · subst e
      omega
    · exact Nat.le_trans (ih e tail i) (Nat.le_add_left _ _)

theorem step_bound {vs : List Nat} {E : Rows} (h : within vs E) (v : Nat) :
    (step v E).length = E.length ∧ within vs (step v E) := by
  unfold step
  split
  next => exact ⟨rfl,h⟩
  next p hp =>
    refine ⟨List.length_map _,?_⟩
    intro e m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    unfold cancel
    split
    · exact bound_add (h p (List.mem_of_find?_eq_some hp)) (h a ma)
    · exact h a ma

/-- Integer separation for a two-sided approximation with t = ceil(N^(1/200)). -/
theorem room (C N t : Nat) (hc : C ≤ t) (ht : 205 ≤ t) (hN : N ≤ t^200) :
    C * N * 2^t * 2^t < 2^((t-1)^2) := by
  have exp : t + t*200 + t + t < (t-1)^2 := by
    cases t with
    | zero => omega
    | succ u =>
      have lower := Nat.mul_le_mul_right u (show 204 ≤ u by omega)
      rw [Nat.succ_sub_one, Nat.pow_two]
      omega
  have lt : t < 2^t := Nat.lt_two_pow_self
  have n : N ≤ (2^t)^200 := Nat.le_trans hN (Nat.pow_le_pow_left (Nat.le_of_lt lt) _)
  calc
    C * N * 2^t * 2^t ≤ 2^t * (2^t)^200 * 2^t * 2^t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_trans hc (Nat.le_of_lt lt)) n))
    _ = 2^(t + t*200 + t + t) := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) exp

#print axioms row_length
#print axioms start_bound
#print axioms step_bound
#print axioms room

end LineCheck

namespace LineCheck

def sample : List Rows :=
  [[]] ++ ([[],[0],[1],[0,1],[0,0],[0,1,0]] : List (List Nat)).flatMap
    (fun v => [[(v,false)],[(v,true)]]) ++
  [[([0],false),([1],false)],[([0,1],true),([1],true)],
   [([0,1],false),([1,0],true)],[([],true),([0,0],true)],
   [([0],true),([0],true)]]

def table (A B C : Rows) : Bool :=
  [false,true].all fun a => [false,true].all fun b =>
    let holds := fun (E : Rows) => E.any fun e => parity (fun i => if i = 0 then a else b) e.1 == e.2
    !(holds A && holds B) || holds C

def mismatchCount : Nat :=
  (sample.flatMap fun A => sample.flatMap fun B => sample.filter fun C =>
    follows A B C != table A B C).length

#eval (sample.length^3, mismatchCount)

def units : CNF Nat := [[(0,true)],[(0,false)]]
def both := units.toLinear
#eval [verify both ([] :: both), verify both (both ++ [[]]), verify both [[]],
       verify both [[],[([0],true)]], verify ([[]] : List Rows) [[]],
       verify both ([[([0],true)]] ++ [[]] ++ both)]

end LineCheck
