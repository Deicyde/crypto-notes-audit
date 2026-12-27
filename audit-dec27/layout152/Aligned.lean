import Std

/-! Note 152, Proposition B.8. A comparison of two layouts.
    A bit is represented by its truth predicate. The full coordinate
    type consists of m active positions, m spare positions, and any rest. -/
namespace Layout152

inductive Axis (I R : Type) where
  | old (i : I)
  | spare (i : I)
  | rest (r : R)

open Axis

structure Input (K : Type) where
  table : K → K → Prop
  sel : K → K → Prop
  word : K → K → Prop

variable {I R : Type}

def crop (x : Input (Axis I R)) : Input I :=
  ⟨fun i j => x.table (.old i) (.old j), fun i j => x.sel (.old i) (.old j),
   fun i j => x.word (.old i) (.old j)⟩

def readRow {K : Type} (m : K → K → Prop) (i : K) := ∃ j, m i j

def Valid {K : Type} (C : (K → Prop) → Prop) (x : Input K) :=
  (∀ i, C (x.table i)) ∧ C (readRow x.word)

def Accept {K : Type} (C : (K → Prop) → Prop) (x : Input K) :=
  Valid C x ∧ ∃ i, readRow x.sel i ∧ readRow x.word ≠ x.table i

def extension (C : (I → Prop) → Prop) (w : Axis I R → Prop) : Prop :=
  C (fun i => w (.old i)) ∧ (∀ i, ¬ w (.spare i)) ∧ (∀ r, ¬ w (.rest r))

/-- A sufficient event for both tests, using just one early witness. -/
theorem overlap (C : (I → Prop) → Prop) (x : Input (Axis I R))
    (valid : Valid (extension C) x)
    (agrees : readRow (crop x).word = fun i => readRow x.word (.old i))
    (witness : ∃ i, readRow (crop x).sel i ∧ readRow (crop x).word ≠ (crop x).table i) :
    Accept (extension C) x ∧ Accept C (crop x) := by
  refine ⟨⟨valid, ?_⟩, ⟨⟨fun i => (valid.1 (.old i)).1, ?_⟩, witness⟩⟩
  · obtain ⟨i, ⟨j, yes⟩, diff⟩ := witness
    refine ⟨.old i, ⟨.old j, yes⟩, fun eq => diff ?_⟩
    exact agrees.trans (congrArg (fun w : Axis I R → Prop => fun j => w (.old j)) eq)
  · rw [agrees]
    exact valid.2.1

/-- Exchange entire selector rows with spare rows of the word matrix. -/
def swap (x : Input (Axis I R)) : Input (Axis I R) where
  table := x.table
  sel
    | .old i => x.word (.spare i)
    | k => x.sel k
  word
    | .spare i => x.sel (.old i)
    | k => x.word k

theorem involution (x : Input (Axis I R)) : swap (swap x) = x := by
  cases x with
  | mk t s w =>
    simp only [swap, Input.mk.injEq, true_and]
    constructor <;> funext i <;> cases i <;> rfl

theorem disjoint (C : (I → Prop) → Prop) (x : Input (Axis I R))
    (h : Accept (extension C) x) : ¬ Accept C (crop (swap x)) := by
  rintro ⟨_, i, ⟨j, on⟩, _⟩
  exact h.1.2.2.1 i ⟨.old j, on⟩

#print axioms overlap
#print axioms involution
#print axioms disjoint

/-- (1 + 1/u)^i ≤ u/(u-i) when i < u, with denominators cleared. -/
theorem geometric (u i : Nat) (h : i ≤ u) :
    (u+1)^i * (u-i) ≤ u^i * u := by
  induction i with
  | zero => simp
  | succ i ih =>
    have active := ih (by omega)
    have inc : (u+1)*(u-(i+1)) ≤ (u-i)*u := by
      have e : u-i = (u-(i+1))+1 := by omega
      rw [e, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_comm u]
      omega
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    calc
      _ ≤ (u+1)^i * ((u-i)*u) := Nat.mul_le_mul_left _ inc
      _ = ((u+1)^i*(u-i))*u := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ active

theorem half (m : Nat) : 2*m ≤ 2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    have := Nat.lt_two_pow_self (n := m)
    omega

theorem growth (m : Nat) :
    (2^m+1)^m ≤ 2 * (2^m)^m := by
  let u := 2^m
  have hu : 2*m ≤ u := half m
  have h := geometric u m (by omega)
  apply Nat.le_of_mul_le_mul_left (c := u-m) _ (by have : 0 < u := Nat.one_le_two_pow; omega)
  rw [Nat.mul_comm (u-m), Nat.mul_comm (u-m), Nat.mul_comm 2 ((2^m)^m), Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (by omega))

/-- Per full row there are c codewords and u·v selector choices.
    Missing means equality to the tested word or a zero selector prefix. -/
def choices (u v c : Nat) := c * (u*v)
def miss (u v c : Nat) := (u+(c-1))*v

theorem single (u v c : Nat) (hu : 1 ≤ u) (hc : 2 ≤ c) :
    2*u * miss u v c ≤ (u+1) * choices u v c := by
  obtain ⟨x, rfl⟩ : ∃ x, u = x+1 := ⟨u-1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, c = y+2 := ⟨c-2, by omega⟩
  unfold miss choices
  rw [show y+2-1 = y+1 by omega]
  have e : (x+1+1)*((y+2)*((x+1)*v)) =
      2*(x+1)*((x+1+(y+1))*v) + y*(x+1)*x*v := by grind
  rw [e]
  exact Nat.le_add_right _ _

theorem misses (m v c : Nat) (hc : 2 ≤ c) :
    2^m * (miss (2^m) v c)^m ≤ 2 * (choices (2^m) v c)^m := by
  have h := Nat.pow_le_pow_left (single (2^m) v c Nat.one_le_two_pow hc) m
  rw [Nat.mul_pow, Nat.mul_pow 2, Nat.mul_pow] at h
  have g := Nat.le_trans h (Nat.mul_le_mul_right _ (growth m))
  apply Nat.le_of_mul_le_mul_left (c := (2^m)^m) _ (Nat.pow_pos Nat.one_le_two_pow)
  calc
    _ = 2^m * (2^m)^m * (miss (2^m) v c)^m := by ac_rfl
    _ ≤ 2 * (2^m)^m * (choices (2^m) v c)^m := g
    _ = _ := by ac_rfl

#print axioms geometric
#print axioms half
#print axioms growth
#print axioms single
#print axioms misses

end Layout152

namespace Layout152

/-- In an OR row that must be nonzero there are x = u·v-1 choices,
    y = (u-1)·v retaining a nonzero prefix and z = v-1 losing it. -/
theorem row (u v : Nat) (hu : 0 < u) (hv : 2 ≤ v) :
    (u*v-1 = (u-1)*v+(v-1)) ∧ u*(v-1) ≤ u*v-1 ∧ u*v-1 ≤ 2*u*(v-1) := by
  have high := Nat.mul_le_mul_left u (show v ≤ 2*(v-1) by omega)
  rw [Nat.mul_comm 2 u, Nat.mul_assoc]
  rw [Nat.sub_mul, Nat.mul_sub, Nat.one_mul, Nat.mul_one]
  have large := Nat.mul_le_mul_right v hu
  rw [Nat.one_mul] at large
  omega

theorem keep (u x y : Nat) (le : y ≤ x) (h : u*x ≤ u*y+x) (t : Nat) :
    u*x^t ≤ u*y^t+t*x^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = u*x^t*x := by ac_rfl
      _ ≤ (u*y^t+t*x^t)*x := Nat.mul_le_mul_right _ ih
      _ = y^t*(u*x)+t*(x^t*x) := by grind
      _ ≤ y^t*(u*y+x)+t*(x^t*x) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
      _ = u*(y^t*y)+(y^t*x+t*(x^t*x)) := by grind
      _ ≤ u*(y^t*y)+(x^t*x+t*(x^t*x)) :=
        Nat.add_le_add_left (Nat.add_le_add_right
          (Nat.mul_le_mul_right x (Nat.pow_le_pow_left le t)) _) _
      _ = _ := by grind

theorem joint (u x y d b m : Nat) (le : y ≤ x)
    (word : u*x ≤ u*y + m*x) (bad : u*b ≤ 2*d) :
    (u-(m+2))*(x*d) ≤ u*(y*(d-b)) := by
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  calc
    _ = u*x*d := by ac_rfl
    _ ≤ (u*y+m*x)*d := Nat.mul_le_mul_right _ word
    _ = u*(y*d)+m*(x*d) := by grind
    _ ≤ u*(y*((d-b)+b))+m*(x*d) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left u (Nat.mul_le_mul_left y (by omega))) _
    _ = u*(y*(d-b))+(y*(u*b)+m*(x*d)) := by grind
    _ ≤ u*(y*(d-b))+(x*(2*d)+m*(x*d)) :=
      Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul le bad) _) _
    _ = _ := by grind

/-- Lower bound for the sufficient overlap event at one fixed word of weight t.
    The left uses *all* valid inputs at that word, including unselected ones. -/
theorem aligned (m e c t : Nat) (he : 1 ≤ e) (hc : 2 ≤ c) (ht : t ≤ m) :
    let u := 2^m
    let v := 2^e
    let d := choices u v c
    let b := miss u v c
    (u-(m+2)) * ((u*v-1)^t * d^(m+e)) ≤
      u * (((u-1)*v)^t * ((d^m-b^m)*d^e)) := by
  intro u v d b
  have hv : 2 ≤ v := Nat.pow_le_pow_right (n := 2) (by decide) he
  obtain ⟨eq, small, _⟩ := row u v Nat.one_le_two_pow hv
  have h : u*(u*v-1) ≤ u*((u-1)*v)+(u*v-1) := by
    rw [eq, Nat.mul_add u ((u-1)*v)]
    omega
  have le : (u-1)*v ≤ u*v-1 := by omega
  have wh := Nat.le_trans (keep u _ _ le h t)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)
  have bc : u*b^m ≤ 2*d^m := misses m v c hc
  rw [Nat.pow_add, ← Nat.mul_assoc _ (d^m-b^m), ← Nat.mul_assoc u]
  rw [← Nat.mul_assoc ((u*v-1)^t), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (joint u _ _ _ _ _ (Nat.pow_le_pow_left le t) wh bc)

/-- For weight r+1, loss in precisely one row has relative frequency at
    least (r+1)/(4·2^m). A single changed coordinate invalidates the codeword. -/
theorem one_lost (m e r : Nat) (he : 1 ≤ e) (hr : r+1 ≤ m) :
    let u := 2^m
    let v := 2^e
    let x := u*v-1
    let y := (u-1)*v
    (r+1)*x^(r+1) ≤ 4*u*((r+1)*(v-1)*y^r) := by
  intro u v x y
  have hv : 2 ≤ v := Nat.pow_le_pow_right (n := 2) (by decide) he
  obtain ⟨eq, small, big⟩ := row u v Nat.one_le_two_pow hv
  have le : y ≤ x := by unfold y x; omega
  have h : u*x ≤ u*y+x := by
    unfold x y
    rw [eq, Nat.mul_add u ((u-1)*v)]
    omega
  have p := keep u x y le h r
  have cap : 2*m ≤ u := half m
  have p' := Nat.mul_le_mul_right (x^r) (show 2*r ≤ u by omega)
  rw [Nat.mul_assoc] at p'
  have yy : x^r ≤ 2*y^r := by
    apply Nat.le_of_mul_le_mul_left (c := u) _ (show 0 < u from Nat.one_le_two_pow)
    rw [Nat.mul_left_comm]
    omega
  rw [Nat.pow_succ]
  calc
    _ ≤ (r+1)*(2*y^r*(2*u*(v-1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul yy big)
    _ = _ := by grind

#print axioms row
#print axioms keep
#print axioms joint
#print axioms aligned
#print axioms one_lost
end Layout152

namespace Layout152

/-- Sharper bound for the selector failure when there are at least four
    codewords. The one-row miss probability is at most 1/4 + 1/u. -/
theorem four (u v c : Nat) (hc : 4 ≤ c) :
    4*u * miss u v c ≤ (u+4) * choices u v c := by
  obtain ⟨y, rfl⟩ : ∃ y, c = y+4 := ⟨c-4, by omega⟩
  unfold miss choices
  rw [show y+4-1 = y+3 by omega]
  have e : (u+4)*((y+4)*(u*v)) =
      4*u*((u+(y+3))*v) + (y*u+4)*u*v := by grind
  rw [e]
  exact Nat.le_add_right _ _

theorem scaled (u i : Nat) (h : 4*i ≤ u) :
    (u+4)^i * (u-4*i) ≤ u^i * u := by
  induction i with
  | zero => simp
  | succ i ih =>
    have active := ih (by omega)
    have inc : (u+4)*(u-4*(i+1)) ≤ (u-4*i)*u := by
      have e : u-4*i = (u-4*(i+1))+4 := by omega
      rw [e, Nat.add_mul, Nat.add_mul, Nat.mul_comm u]
      omega
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    calc
      _ ≤ (u+4)^i * ((u-4*i)*u) := Nat.mul_le_mul_left _ inc
      _ = ((u+4)^i*(u-4*i))*u := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ active

theorem sharp_misses (m v c : Nat) (hm : 6 ≤ m) (hc : 4 ≤ c) :
    (2^m)^2 * (miss (2^m) v c)^m ≤ 2 * (choices (2^m) v c)^m := by
  have hu : 8*m ≤ 2^m := by
    obtain ⟨i, rfl⟩ : ∃ i, m = 6+i := ⟨m-6, by omega⟩
    clear hm
    induction i with
    | zero => decide
    | succ i ih =>
      rw [← Nat.add_assoc, Nat.pow_succ]
      omega
  have growth4 : (2^m+4)^m ≤ 2 * (2^m)^m := by
    have h := scaled (2^m) m (by omega)
    apply Nat.le_of_mul_le_mul_left (c := 2^m-4*m) _ (by omega)
    rw [Nat.mul_comm (2^m-4*m), Nat.mul_comm (2^m-4*m),
        Nat.mul_comm 2 ((2^m)^m), Nat.mul_assoc]
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (by omega))
  have h := Nat.pow_le_pow_left (four (2^m) v c hc) m
  rw [Nat.mul_pow, Nat.mul_pow 4, Nat.mul_pow] at h
  have g := Nat.le_trans h (Nat.mul_le_mul_right _ growth4)
  have square : (2^m)^2 = 4^m := by
    rw [Nat.pow_succ, Nat.pow_one, ← Nat.mul_pow]
  rw [square]
  apply Nat.le_of_mul_le_mul_left (c := (2^m)^m) _ (Nat.pow_pos Nat.one_le_two_pow)
  calc
    _ = 4^m * (2^m)^m * (miss (2^m) v c)^m := by ac_rfl
    _ ≤ 2 * (2^m)^m * (choices (2^m) v c)^m := g
    _ = _ := by ac_rfl

#print axioms four
#print axioms scaled
#print axioms sharp_misses
end Layout152
