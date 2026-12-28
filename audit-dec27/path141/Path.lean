import Std

/- A path of binary constraints over Fin 3.  Indices run from 1 to k.
   No Mathlib or upstream project imports are required. -/
namespace Path141

abbrev D := Fin 3

def left (x a : D) : Prop := x = 0 ↔ a ≠ 2
def right (x a : D) : Prop := x = 0 → a ≠ 0
def choose (a x : D) : Prop := (a = 0 → x = 0) ∧ (a = 1 → x ≠ 0)
def link (a b : D) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 2)

private instance decLeft (x a : D) : Decidable (left x a) := by unfold left; infer_instance
private instance decRight (x a : D) : Decidable (right x a) := by unfold right; infer_instance
private instance decChoose (a x : D) : Decidable (choose a x) := by unfold choose; infer_instance
private instance decLink (a b : D) : Decidable (link a b) := by unfold link; infer_instance

def join (a b : D) := if a ≤ b then b else a

theorem join_val : ∀ a b, (join a b).val = max a.val b.val := by decide

def MaxClosed (R : D → D → Prop) : Prop :=
  ∀ a b c d, R a b → R c d → R (join a c) (join b d)

theorem max_closed : MaxClosed left ∧ MaxClosed right ∧ MaxClosed choose ∧ MaxClosed link := by
  unfold MaxClosed
  exact ⟨by decide, by decide, by decide, by decide⟩

theorem max_laws : (∀ x : D, join x x = x) ∧ (∀ x y : D, join x y = join y x) := by
  decide

inductive Var (k : Nat) where
  | x (i : Nat) (lo : 1 ≤ i) (hi : i ≤ k)
  | a (i : Nat) (lo : 2 ≤ i) (hi : i < k)
  deriving DecidableEq

open Var
abbrev Part (k : Nat) := Var k → Option D
variable {k : Nat}

/-- A constraint is tested only if both of its arguments are assigned. -/
def test (R : D → D → Prop) (u v : Option D) : Prop :=
  ∀ b c, u = some b → v = some c → R b c

structure Legal (hk : 3 ≤ k) (y : Part k) : Prop where
  start : test left (y (x 1 (by omega) (by omega))) (y (a 2 (by omega) (by omega)))
  finish : test right (y (x k (by omega) (by omega))) (y (a (k-1) (by omega) (by omega)))
  inner : ∀ i (lo : 2 ≤ i) (hi : i < k),
    test choose (y (a i lo hi)) (y (x i (by omega) (by omega)))
  step : ∀ i (lo : 2 ≤ i) (hi : i+1 < k),
    test link (y (a i lo (by omega))) (y (a (i+1) (by omega) hi))

def zeroLeaves : Part k
  | .x .. => some 0
  | .a .. => none

theorem zero_legal (hk : 3 ≤ k) : Legal hk zeroLeaves := by
  constructor <;> simp [test, zeroLeaves]

def state (i j : Nat) : D := if i < j then 0 else if i = j then 1 else 2

def filled (u : Nat → D) (j : Nat) : Var k → D
  | .x i _ _ => u i
  | .a i _ _ => state i j

theorem states_link (i j : Nat) : link (state i j) (state (i+1) j) := by
  by_cases l : i+1 < j
  · exact .inl ⟨by simp [state, show i < j by omega], by simp [state,l]⟩
  by_cases e : i+1 = j
  · exact .inr (.inl ⟨by simp [state, show i < j by omega], by simp [state, e]⟩)
  by_cases t : i = j
  · exact .inr (.inr (.inl ⟨by simp [state,t], by simp [state,l,e]⟩))
  · exact .inr (.inr (.inr ⟨by simp [state, show ¬i < j by omega, t], by simp [state,l,e]⟩))

private theorem test_some {R : D → D → Prop} {b c : D} (h : R b c) :
    test R (some b) (some c) := by
  intro u v hu hv
  rw [← Option.some.inj hu, ← Option.some.inj hv]
  exact h

/-- u need only be specified on 1,...,k. The first nonzero leaf can
    be either endpoint. -/
theorem fill_solution (hk : 3 ≤ k) (u : Nat → D) (j : Nat)
    (lo : 1 ≤ j) (hi : j ≤ k) (nz : u j ≠ 0)
    (first : ∀ i, 1 ≤ i → i < j → u i = 0) :
    Legal hk (fun v => some (filled u j v)) ∧
    ∀ i (l : 1 ≤ i) (h : i ≤ k), filled u j (x i l h) = u i := by
  refine ⟨⟨test_some ?_, test_some ?_, fun i _ _ => test_some ?_,
    fun i _ _ => test_some (states_link i j)⟩, fun _ _ _ => rfl⟩
  · change u 1 = 0 ↔ state 2 j ≠ 2
    by_cases e : j = 1
    · subst j; simp [state, nz]
    · have before := first 1 (by omega) (by omega)
      by_cases e2 : j = 2
      · subst j; simp [state,before]
      · simp [state,before, show 2 < j by omega]
  · change u k = 0 → state (k-1) j ≠ 0
    intro h
    have : j ≠ k := by intro hj; exact nz (hj ▸ h)
    simp only [state, ite_eq_right (show ¬ k - 1 < j by omega)]
    split <;> decide
  · change choose (state i j) (u i)
    by_cases l : i < j
    · simp [choose, state, l, first i (by omega) l]
    by_cases e : i = j
    · subst i; simp [choose, state, nz]
    · simp [choose, state, l, e]

theorem nonzero_completion (hk : 3 ≤ k) (u : Nat → D)
    (nonzero : ∃ i, 1 ≤ i ∧ i ≤ k ∧ u i ≠ 0) :
    ∃ t : Var k → D, Legal hk (fun v => some (t v)) ∧
      ∀ i (l : 1 ≤ i) (h : i ≤ k), t (x i l h) = u i := by
  have first (n : Nat) (someLeaf : ∃ i, 1 ≤ i ∧ i ≤ n ∧ u i ≠ 0) :
      ∃ j, 1 ≤ j ∧ j ≤ n ∧ u j ≠ 0 ∧ ∀ i, 1 ≤ i → i < j → u i = 0 := by
    induction n with
    | zero => obtain ⟨_,_,_,_⟩ := someLeaf; omega
    | succ n ih =>
      by_cases earlier : ∃ i, 1 ≤ i ∧ i ≤ n ∧ u i ≠ 0
      · obtain ⟨j,lo,hi,nz,before⟩ := ih earlier
        exact ⟨j,lo,by omega,nz,before⟩
      · obtain ⟨j,lo,hi,nz⟩ := someLeaf
        refine ⟨j,lo,hi,nz,fun i l h => ?_⟩
        by_cases zero : u i = 0
        · exact zero
        · exact False.elim (earlier ⟨i,l,by omega,zero⟩)
  obtain ⟨j,lo,hi,nz,before⟩ := first k nonzero
  exact ⟨_, fill_solution hk u j lo hi nz before⟩

def tail (k i : Nat) : List (Var k) :=
  List.ofFn fun q : Fin (k-i) => x (i+q.val+1) (by omega) (by omega)

def window (i : Nat) (lo : 2 ≤ i) (hi : i < k) := a i lo hi :: tail k i

theorem tail_length (k i : Nat) : (tail k i).length = k-i := by simp [tail]

theorem window_size (i : Nat) (lo : 2 ≤ i) (hi : i < k) :
    (window i lo hi).length = k-i+1 ∧ (window i lo hi).length+1 ≤ k := by
  rw [window, List.length_cons, tail_length]
  exact ⟨rfl, by omega⟩

theorem mem_tail (i j : Nat) (lo : 1 ≤ j) (hi : j ≤ k) :
    x j lo hi ∈ tail k i ↔ i < j := by
  rw [tail, List.mem_ofFn]
  constructor
  · rintro ⟨q,hq⟩
    have e := (Var.x.inj hq)
    omega
  · intro h
    refine ⟨⟨j-i-1, by omega⟩, ?_⟩
    simp only [Var.x.injEq]
    omega

theorem aux_not_tail (i j : Nat) (lo : 2 ≤ j) (hi : j < k) :
    a j lo hi ∉ tail k i := by simp [tail, List.mem_ofFn]

theorem tail_nodup (k i : Nat) : (tail k i).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro p q hp hq lt eq
  simp only [tail, List.getElem_ofFn, Var.x.injEq] at eq
  omega

theorem window_nodup (i : Nat) (lo : 2 ≤ i) (hi : i < k) :
    (window i lo hi).Nodup :=
  List.nodup_cons.mpr ⟨aux_not_tail i i lo hi, tail_nodup k i⟩

def update (y : Part k) (v : Var k) (b : D) : Part k :=
  fun w => if w = v then some b else y w

def restrict (y : Part k) (vs : List (Var k)) : Part k :=
  fun w => if w ∈ vs then y w else none

def Covers (y : Part k) (vs : List (Var k)) : Prop :=
  ∀ w, y w ≠ none → w ∈ vs

theorem restrict_covers (y : Part k) (vs : List (Var k)) : Covers (restrict y vs) vs := by
  intro w h
  by_cases hw : w ∈ vs
  · exact hw
  · simp [restrict,hw] at h

theorem zero_scope (v : Var k) : zeroLeaves v ≠ none ↔ v ∈ tail k 0 := by
  cases v with
  | x j l h => rw [mem_tail]; simp [zeroLeaves]; omega
  | a j l h => simp [zeroLeaves, aux_not_tail]

/-- Only the required implications of consistency. A list covering the
    assigned variables has length at least their cardinality, so the
    ordinary level-(k+1) extension rule suffices even if the list repeats. -/
structure Family (hk : 3 ≤ k) (Z : Part k → Prop) : Prop where
  legal : ∀ y, Z y → Legal hk y
  down : ∀ y, Z y → ∀ vs, Z (restrict y vs)
  up : ∀ y, Z y → ∀ vs, Covers y vs → vs.length < k+1 →
    ∀ v, y v = none → ∃ b, Z (update y v b)

/-- Track the forced zero at a_i and the remaining zero leaves. -/
def Reached (Z : Part k → Prop) (i : Nat) (lo : 2 ≤ i) (hi : i < k) : Prop :=
  ∃ y, Z y ∧ y (a i lo hi) = some 0 ∧
    ∀ j (l : i < j) (h : j ≤ k), y (x j (by omega) h) = some 0

theorem start_unique : ∀ x y b c, left x b → choose b y → left x c → choose c y → b = c := by
  unfold left choose
  decide

theorem next_unique : ∀ a x b c, link a b → choose b x → link a c → choose c x → b = c := by
  decide

theorem initial_force : ∀ b, left 0 b → choose b 0 → b = 0 := by
  unfold left choose
  decide

theorem step_force : ∀ b, link 0 b → choose b 0 → b = 0 := by
  unfold link choose
  decide

namespace Family
variable {hk : 3 ≤ k} {Z : Part k → Prop} (F : Family hk Z)
include F

theorem initial (hz : Z zeroLeaves) : Reached Z 2 (by omega) (by omega) := by
  let v : Var k := a 2 (by omega) (by omega)
  obtain ⟨b,hb⟩ := F.up zeroLeaves hz (tail k 0) (fun w => (zero_scope w).mp)
    (by rw [tail_length]; omega) v rfl
  have good := F.legal _ hb
  have here : update zeroLeaves v b v = some b := by simp [update]
  have leaf (j : Nat) (l : 1 ≤ j) (h : j ≤ k) :
      update zeroLeaves v b (x j l h) = some 0 := by simp [update,v,zeroLeaves]
  have eq := initial_force b (good.start 0 b (leaf _ _ _) here)
    (good.inner 2 (by omega) (by omega) b 0 here (leaf _ _ _))
  exact ⟨_,hb,eq ▸ here,fun j _ h => leaf j (by omega) h⟩

theorem advance (i : Nat) (lo : 2 ≤ i) (hi : i+1 < k)
    (ih : Reached Z i lo (by omega)) : Reached Z (i+1) (by omega) hi := by
  obtain ⟨y,hy,old,later⟩ := ih
  let u : Var k := a i lo (by omega)
  let v : Var k := a (i+1) (by omega) hi
  let vs := window i lo (by omega : i < k)
  have free : restrict y vs v = none := by
    simp [restrict, vs, window, v, aux_not_tail]
  obtain ⟨b,hb⟩ := F.up _ (F.down _ hy vs) vs (restrict_covers _ _)
    (by have := (window_size i lo (by omega : i < k)).2; unfold vs; omega) v free
  have good := F.legal _ hb
  have prev : update (restrict y vs) v b u = some 0 := by
    simp [update, restrict, u, v, vs, window, old]
  have here : update (restrict y vs) v b v = some b := by simp [update]
  have leaf (j : Nat) (l : i < j) (h : j ≤ k) :
      update (restrict y vs) v b (x j (by omega) h) = some 0 := by
    simp [update, restrict, v, vs, window, mem_tail, l, later j l h]
  have eq := step_force b (good.step i lo hi 0 b prev here)
    (good.inner (i+1) (by omega) hi b 0 here (leaf _ (by omega) (by omega)))
  exact ⟨_,hb,eq ▸ here,fun j l h => leaf j (by omega) h⟩

theorem reach (hz : Z zeroLeaves) (i : Nat) (lo : 2 ≤ i) (hi : i < k) :
    Reached Z i lo hi := by
  induction i with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 1
    · subst j; exact F.initial hz
    · exact F.advance j (by omega) hi (ih (by omega) (by omega))

theorem excludes_zero : ¬ Z zeroLeaves := by
  intro hz
  obtain ⟨y,hy,last,tailZero⟩ := F.reach hz (k-1) (by omega) (by omega)
  exact (F.legal _ hy).finish 0 0 (tailZero k (by omega) (Nat.le_refl k)) last rfl rfl

end Family

def Agrees (t : Var k → D) (y : Part k) : Prop :=
  ∀ v b, y v = some b → t v = b

theorem solution_family (hk : 3 ≤ k) (t : Var k → D)
    (good : Legal hk (fun v => some (t v))) : Family hk (Agrees t) := by
  constructor
  · intro y hy
    have pull (u v : Var k) {R} (h : test R (some (t u)) (some (t v))) :
        test R (y u) (y v) := fun b c hb hc =>
      h b c (congrArg some (hy u b hb)) (congrArg some (hy v c hc))
    exact ⟨pull _ _ good.start, pull _ _ good.finish,
      fun i l h => pull _ _ (good.inner i l h), fun i l h => pull _ _ (good.step i l h)⟩
  · intro y hy vs w b hb
    by_cases h : w ∈ vs
    · exact hy w b (by simpa [restrict,h] using hb)
    · simp [restrict,h] at hb
  · intro y hy _ _ _ v _
    refine ⟨t v, fun w b hb => ?_⟩
    by_cases h : w = v
    · subst w; simpa [update] using hb
    · exact hy w b (by simpa [update,h] using hb)

theorem no_zero_completion (hk : 3 ≤ k) (t : Var k → D)
    (good : Legal hk (fun v => some (t v))) : ¬ Agrees t zeroLeaves :=
  (solution_family hk t good).excludes_zero

#print axioms nonzero_completion
#print axioms no_zero_completion
#print axioms tail_nodup
#print axioms window_nodup
#print axioms join_val
#print axioms start_unique
#print axioms next_unique
#print axioms initial_force
#print axioms step_force
#print axioms max_closed
#print axioms max_laws
#print axioms zero_legal
#print axioms fill_solution
#print axioms tail_length
#print axioms window_size
#print axioms mem_tail
#print axioms zero_scope
#print axioms Family.initial
#print axioms Family.advance
#print axioms Family.reach
#print axioms Family.excludes_zero
end Path141
