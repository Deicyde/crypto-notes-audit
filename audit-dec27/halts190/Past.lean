import Std

/- Adapted under CC0 from the pinned shared WhilePrograms.lean lines
   9–40 and 60–64. The register update is specialized to Nat → Nat.
   Search states exactly the two logical obligations in Minsky.lean
   78–81 with the witness predicate used at 95–96. -/
namespace Before.SearchCheck
local notation "ℕ" => Nat
def update (s : Nat → Nat) (i n j : Nat) := if j = i then n else s j

/-- Programs on counters that are numbered `0, 1, 2, …`. A decrement leaves 0 unchanged, and `loop i p` repeats `p` while
the counter `i` is not zero. -/
inductive WhileProgram
  | inc (i : ℕ)
  | dec (i : ℕ)
  | seq (p q : WhileProgram)
  | loop (i : ℕ) (p : WhileProgram)

namespace WhileProgram

/-- `p.Runs s s'`: started with the counters `s`, the program ends with the counters `s'`. -/
inductive Runs : WhileProgram → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | inc {i s} : Runs (inc i) s (update s i (s i + 1))
  | dec {i s} : Runs (dec i) s (update s i (s i - 1))
  | seq {p q s u v} : Runs p s u → Runs q u v → Runs (seq p q) s v
  | done {i p s} : s i = 0 → Runs (loop i p) s s
  | again {i p s u v} : s i ≠ 0 → Runs p s u → Runs (loop i p) u v → Runs (loop i p) s v

variable {p : WhileProgram} {s u v : ℕ → ℕ} {i : ℕ}

theorem Runs.congr (h : p.Runs s u) (eq : u = v) : p.Runs s v := eq ▸ h

theorem Runs.unique (h : p.Runs s u) (h' : p.Runs s v) : u = v := by
  induction h generalizing v with
  | inc | dec => cases h'; rfl
  | seq _ _ a b => cases h' with | seq h h' => exact b (a h ▸ h')
  | done z => cases h' with
    | done => rfl
    | again ne => exact absurd z ne
  | again ne _ _ a b => cases h' with
    | done z => exact absurd z ne
    | again _ h h' => exact b (a h ▸ h')
/-- The counters that begin with the given list and are zero after it. -/
@[simp] def regs : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => regs l i

def Search (p : WhileProgram) (x y : Nat → Nat) : Prop :=
  ∀ n, ((∃ t, x t = n) → ∃ t, x t = n ∧ p.Runs (regs [n]) (regs [0, y t])) ∧
    ∀ v, p.Runs (regs [n]) v → ∃ t, x t = n

variable {p : WhileProgram} {x y : Nat → Nat}

/-- Restore the conclusion discarded when the source specializes to
    listed inputs. The output is pinned down at every register. -/
theorem exact_index (inj : ∀ i j, x i = x j → i = j) (h : Search p x y)
    (n : Nat) (v : Nat → Nat) :
    p.Runs (regs [n]) v ↔ ∃ t, x t = n ∧ v = regs [0,y t] := by
  constructor
  · intro run
    obtain ⟨t,ht,other⟩ := (h n).1 ((h n).2 v run)
    exact ⟨t,ht,run.unique other⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨u,hu,other⟩ := (h n).1 ⟨t,ht⟩
    obtain rfl := inj u t (hu.trans ht.symm)
    exact other

theorem no_predecessor (inj : ∀ i j, x i = x j → i = j) (first : x 0 = 0)
    (h : Search p (fun i => x (i+1)) x) (v : Nat → Nat) :
    ¬ p.Runs (regs [0]) v := by
  intro run
  obtain ⟨i,hi⟩ := (h 0).2 v run
  exact Nat.succ_ne_zero i (inj _ 0 (hi.trans first.symm))

end WhileProgram
end Before.SearchCheck

#print axioms Before.SearchCheck.WhileProgram.exact_index
#print axioms Before.SearchCheck.WhileProgram.no_predecessor

/-! The labels of a possibly finite past and an infinite future.
    A negative slot i+1 steps before the origin carries the i-th
    distinct entry of a partial enumeration. -/
namespace Before

structure Data (x : Nat → Nat) (past : Nat → Nat → Prop) : Prop where
  first : x 0 = 0
  new : ∀ i j, x i = x j → i = j
  one : ∀ i m n, past i m → past i n → m = n
  once : ∀ i j n, past i n → past j n → i = j
  previous : ∀ i n, past (i+1) n → ∃ m, past i m
  apart : ∀ i j, ¬past i (x j)

variable {x : Nat → Nat} {past : Nat → Nat → Prop}

/-- Slot zero always exists even when the past is empty. -/
def slot (x : Nat → Nat) (past : Nat → Nat → Prop) : Int → Nat → Prop
  | .ofNat i, n => x i = n
  | .negSucc i, n => past i n

def Link (x : Nat → Nat) (past : Nat → Nat → Prop) (a b : Nat) :=
  ∃ i : Int, slot x past i a ∧ slot x past (i+1) b

theorem future (x : Nat → Nat) (past : Nat → Nat → Prop) (i : Nat) :
    Link x past (x i) (x (i+1)) := ⟨.ofNat i, rfl, rfl⟩

theorem older {i a b : Nat} (ha : past (i+1) a) (hb : past i b) :
    Link x past a b := ⟨.negSucc (i+1), ha, hb⟩

theorem newest (x : Nat → Nat) {a : Nat} (ha : past 0 a) :
    Link x past a (x 0) := ⟨.negSucc 0, ha, rfl⟩

variable (d : Data x past)
include d

theorem one (i : Int) (m n : Nat) (u : slot x past i m) (v : slot x past i n) : m = n := by
  cases i with
  | ofNat i => exact Eq.trans (Eq.symm u) v
  | negSucc i => exact d.one i m n u v

theorem once (i j : Int) (n : Nat) (u : slot x past i n) (v : slot x past j n) : i = j := by
  cases i <;> cases j <;> simp only [slot] at u v
  · exact congrArg Int.ofNat (d.new _ _ (u.trans v.symm))
  · exact (d.apart _ _ (u.symm ▸ v)).elim
  · exact (d.apart _ _ (v.symm ▸ u)).elim
  · exact congrArg Int.negSucc (d.once _ _ n u v)

theorem partial_bijection {a b c e : Nat} (h : Link x past a b) (k : Link x past c e) :
    a = c ↔ b = e := by
  obtain ⟨i,u,v⟩ := h
  obtain ⟨j,s,t⟩ := k
  constructor
  · rintro rfl
    obtain rfl := once d i j _ u s
    exact one d _ _ _ v t
  · rintro rfl
    have : i + 1 = j + 1 := once d _ _ _ v t
    obtain rfl : i = j := by omega
    exact one d _ _ _ u s

def back (x : Nat → Nat) (past : Nat → Nat → Prop) (b : Nat) : Prop :=
  b = x 0 ∨ ∃ i, past i b

theorem backward_closed {a b : Nat} (h : Link x past a b) (hb : back x past b) :
    ∃ i, past i a := by
  obtain ⟨i,u,v⟩ := h
  cases i with
  | negSucc i => exact ⟨i,u⟩
  | ofNat i =>
    have h' : x (i+1) = b := v
    subst b
    rcases hb with eq | ⟨j, eq⟩
    · exact (Nat.succ_ne_zero i (d.new _ _ eq)).elim
    · exact (d.apart j _ eq).elim

theorem previous_zero (n : Nat) : Link x past n 0 ↔ past 0 n := by
  constructor
  · rintro ⟨i,u,v⟩
    have : i + 1 = 0 := once d _ 0 _ v d.first
    obtain rfl : i = Int.negSucc 0 := by omega
    exact u
  · intro h
    simpa only [d.first] using newest x h

theorem previous_slot {i n : Nat} (h : past i n) (m : Nat) :
    Link x past m n ↔ past (i+1) m := by
  constructor
  · rintro ⟨j,u,v⟩
    have : j + 1 = Int.negSucc i := once d _ _ n v h
    obtain rfl : j = Int.negSucc (i+1) := by omega
    exact u
  · exact fun t => older t h

end Before

#print axioms Before.partial_bijection
#print axioms Before.backward_closed
#print axioms Before.previous_zero
#print axioms Before.previous_slot

namespace Before
variable {X : Type} {R : X → X → Prop} {L : Int → X} {x y z : X}
def rev (R : X → X → Prop) (a b : X) := R b a
def Det (R : X → X → Prop) := ∀ a b c, R a b → R a c → b = c
def off (L : Int → X) (a : X) := ∀ n, a ≠ L n

inductive Reach (R : X → X → Prop) (a : X) : X → Prop where
  | refl : Reach R a a
  | tail {b c} : Reach R a b → R b c → Reach R a c

/-- A segment from a to b whose vertices except the last are off the line. -/
inductive Inside (R : X → X → Prop) (L : Int → X) : X → X → Prop where
  | endAt (a) : Inside R L a a
  | next {a b c} : off L a → R a b → Inside R L b c → Inside R L a c

/-- At least one step, no intermediate line visit. -/
def Trip (R : X → X → Prop) (L : Int → X) (a b : X) :=
  ∃ u, R a u ∧ Inside R L u b

/-- The first step enters a forward-invariant region disjoint from L. -/
def Stays (R : X → X → Prop) (L : Int → X) (a : X) :=
  ∃ S : X → Prop, (∃ u, R a u ∧ S u) ∧
    ∀ u, S u → off L u ∧ ∃ v, R u v ∧ S v

theorem Trip.reach (t : Trip R L x y) (h : Reach R z x) : Reach R z y := by
  obtain ⟨u,e,p⟩ := t
  have start := h.tail e
  clear e
  induction p with
  | endAt => exact start
  | next _ step _ ih => exact ih (start.tail step)

theorem Trip.reverse (t : Trip R L x y) : Trip (rev R) L y x := by
  obtain ⟨u,e,p⟩ := t
  have base : Trip (rev R) L u x := ⟨x,e,.endAt _⟩
  clear e
  induction p with
  | endAt => exact base
  | next p step _ ih =>
    obtain ⟨z,e,w⟩ := base
    exact ih ⟨_,step,.next p e w⟩

variable {A : Int → Prop}

/-- Live points are either on a known route to an allowed visit,
    or in an off-line region with no dead ends. -/
def Live (R : X → X → Prop) (L : Int → X) (A : Int → Prop) (a : X) :=
  (∃ n, A n ∧ Inside R L a (L n)) ∨
    ∃ S : X → Prop, S a ∧ ∀ u, S u → off L u ∧ ∃ v, R u v ∧ S v

def Continues (R : X → X → Prop) (L : Int → X) (A : Int → Prop) :=
  ∀ n, A n → (∃ m, A m ∧ Trip R L (L n) (L m)) ∨ Stays R L (L n)

theorem continue_live (steps : Continues R L A) (live : Live R L A x) :
    ∃ y, R x y ∧ Live R L A y := by
  rcases live with ⟨n,hn,p⟩ | ⟨S,hS,stay⟩
  · cases p with
    | endAt =>
      rcases steps n hn with ⟨m,hm,y,e,p⟩ | ⟨S,⟨y,e,hy⟩,stay⟩
      · exact ⟨y,e,.inl ⟨m,hm,p⟩⟩
      · exact ⟨y,e,.inr ⟨S,hy,stay⟩⟩
    | next _ e q => exact ⟨_,e,.inl ⟨n,hn,q⟩⟩
  · obtain ⟨y,e,hy⟩ := (stay x hS).2
    exact ⟨y,e,.inr ⟨S,hy,stay⟩⟩

theorem all_live (det : Det R) (steps : Continues R L A) (start : A 1)
    (path : Reach R (L 1) y) : Live R L A y := by
  induction path with
  | refl => exact .inl ⟨1,start,.endAt _⟩
  | tail _ edge ih =>
    obtain ⟨_,e,v⟩ := continue_live steps ih
    exact det _ _ _ e edge ▸ v

theorem only_visits (inj : ∀ a b, L a = L b → a = b) {m : Int}
    (live : Live R L A (L m)) : A m := by
  rcases live with ⟨n,hn,p⟩ | ⟨S,hS,stay⟩
  · generalize h : L m = u at p
    cases p with
    | endAt => exact inj _ _ h.symm ▸ hn
    | next outside _ _ => exact (outside _ h.symm).elim
  · exact ((stay _ hS).1 m rfl).elim

def Every (R : X → X → Prop) (x : X) :=
  ∀ y, Reach R x y → ∃ z, R y z

theorem runs (det : Det R) (steps : Continues R L A) (start : A 1) : Every R (L 1) := by
  intro y h
  obtain ⟨z,s,_⟩ := continue_live steps (all_live det steps start h)
  exact ⟨z,s⟩

end Before

#print axioms Before.Trip.reach
#print axioms Before.Trip.reverse
#print axioms Before.only_visits
#print axioms Before.all_live
#print axioms Before.runs

namespace Before
variable {X : Type} {R : X → X → Prop} {L : Int → X}

def Strict (R : X → X → Prop) (a b : X) := ∃ u, R a u ∧ Reach R u b

theorem positive {a b : X} (t : Trip R L a b) : Strict R a b := by
  obtain ⟨u,e,p⟩ := t
  refine ⟨u,e,?_⟩
  have first : Reach R u u := .refl
  clear e
  suffices ∀ v w, Inside R L v w → Reach R u v → Reach R u w from this _ _ p first
  intro v w seg
  induction seg with
  | endAt => exact id
  | next _ edge _ ih => exact fun h => ih (h.tail edge)

theorem strict_only {A : Int → Prop} {b : X} (det : Det R) (steps : Continues R L A)
    (start : (∃ m, A m ∧ Trip R L (L 1) (L m)) ∨ Stays R L (L 1))
    (path : Strict R (L 1) b) : Live R L A b := by
  obtain ⟨y,e,p⟩ := path
  have good : Live R L A y := by
    rcases start with ⟨m,hm,z,f,q⟩ | ⟨S,⟨z,f,hz⟩,stay⟩
    · exact det _ _ _ f e ▸ (show Live R L A z from .inl ⟨m,hm,q⟩)
    · exact det _ _ _ f e ▸ (show Live R L A z from .inr ⟨S,hz,stay⟩)
  induction p with
  | refl => exact good
  | tail _ edge ih =>
    obtain ⟨_,e',v⟩ := continue_live steps ih
    exact det _ _ _ e' edge ▸ v

def label (n : Nat) : Int := ((2^n : Nat) : Int)
def pos (x : Nat → Nat) (m : Int) := ∃ i, m = label (x i)
def neg (past : Nat → Nat → Prop) (m : Int) := ∃ i n, past i n ∧ m = label n

/-- Conditions on the components and their wiring, distinct from any
    assumptions on the number or order of visits of the closed network.
    F, P, M are forward passages of the two evaluators and the move.
    Pinf means the predecessor evaluator runs forever, without an exit. -/
structure Cycle (x : Nat → Nat) (past : Nat → Nat → Prop) (R : X → X → Prop) (L : Int → X) where
  distinguish : ∀ i j, L i = L j → i = j
  unique : Det R
  backUnique : Det (rev R)
  F : Nat → Nat → Prop
  P : Nat → Nat → Prop
  M : Nat → Nat → Prop
  Pinf : Nat → Prop
  forward : ∀ i j, Link x past i j → F (2^i) (2^i * 3^j)
  previous : ∀ i j, Link x past i j → P (3^j) (3^j * 2^i)
  diverges : ∀ j, (¬∃ i, Link x past i j) → Pinf (3^j)
  move : ∀ j : Nat, M (3^j) (2^j)
  join : ∀ a b c f, F a b → P c b → M c f → Trip R L (L a) (L f)
  stay : ∀ c f, M c f → Pinf c → Stays (rev R) L (L f)

namespace Cycle
variable {x : Nat → Nat} {past : Nat → Nat → Prop}
variable (c : Cycle x past R L)

theorem weak (i : Nat) :
    c.F (2^x i) (2^x i * 3^x (i+1)) ∧ c.P (3^x (i+1)) (3^x (i+1) * 2^x i) :=
  ⟨c.forward _ _ (future x past i), c.previous _ _ (future x past i)⟩

include c
theorem step {i j : Nat} (h : Link x past i j) : Trip R L (L (label i)) (L (label j)) := by
  have p := c.previous _ _ h
  rw [Nat.mul_comm] at p
  exact c.join _ _ _ _ (c.forward _ _ h) p (c.move j)

theorem next : Continues R L (pos x) := by
  rintro _ ⟨i,rfl⟩
  exact .inl ⟨_, ⟨i+1,rfl⟩, c.step (future x past i)⟩

variable (d : Data x past)
include d
theorem pastStep {n : Nat} (h : back x past n) :
    (∃ m, neg past m ∧ Trip (rev R) L (L (label n)) (L m)) ∨
    Stays (rev R) L (L (label n)) := by
  by_cases e : ∃ i, Link x past i n
  · obtain ⟨i,t⟩ := e
    obtain ⟨k,hk⟩ := backward_closed d t h
    exact .inl ⟨_,⟨k,i,hk,rfl⟩,(c.step t).reverse⟩
  · exact .inr (c.stay _ _ (c.move n) (c.diverges n e))

theorem pastSteps : Continues (rev R) L (neg past) := by
  rintro _ ⟨i,n,h,rfl⟩
  exact c.pastStep d (.inr ⟨i,h⟩)

theorem enter : (∃ m, neg past m ∧ Trip (rev R) L (L 1) (L m)) ∨ Stays (rev R) L (L 1) := by
  exact c.pastStep d (n := 0) (.inl d.first.symm)

theorem forward_hits (m : Int) : Reach R (L 1) (L m) ↔ pos x m := by
  have first : label (x 0) = 1 := by rw [d.first]; rfl
  constructor
  · exact fun p => only_visits c.distinguish (all_live c.unique c.next ⟨0,first.symm⟩ p)
  · rintro ⟨i,rfl⟩
    induction i with
    | zero => rw [first]; exact .refl
    | succ i ih => exact (c.step (future x past i)).reach ih

theorem backward_hits (m : Int) : Strict (rev R) (L 1) (L m) ↔ neg past m := by
  constructor
  · exact fun p => only_visits c.distinguish (strict_only c.backUnique (c.pastSteps d) (c.enter d) p)
  · rintro ⟨i,n,h,rfl⟩
    induction i generalizing n with
    | zero =>
      have q := (c.step (newest x h)).reverse
      rw [d.first] at q
      exact positive q
    | succ i ih =>
      obtain ⟨n',t⟩ := d.previous i n h
      obtain ⟨u,e,p⟩ := ih n' t
      exact ⟨u,e,(c.step (older h t)).reverse.reach p⟩

theorem all_iterates : Every R (L 1) ∧ Every (rev R) (L 1) := by
  have first : pos x 1 := ⟨0,by rw [d.first]; rfl⟩
  refine ⟨runs c.unique c.next first, ?_⟩
  let A := fun m => m = 1 ∨ neg past m
  have a : Continues (rev R) L A := by
    intro n h
    have t : (∃ m, neg past m ∧ Trip (rev R) L (L n) (L m)) ∨ Stays (rev R) L (L n) := by
      rcases h with rfl | p
      · exact c.enter d
      · exact c.pastSteps d n p
    exact t.imp_left fun ⟨m,p,u⟩ => ⟨m,.inr p,u⟩
  exact runs c.backUnique a (.inl rfl)

end Cycle
end Before

#print axioms Before.Cycle.weak
#print axioms Before.Cycle.step
#print axioms Before.Cycle.forward_hits
#print axioms Before.Cycle.backward_hits
#print axioms Before.Cycle.all_iterates

/-! This direction uses only the original forward passages and determinism.
    No extended graph or assumption about visits before the start is used. -/
namespace Before
variable {X : Type} {R : X → X → Prop} {L : Int → X} {a b c : X}

theorem back_and_forth (p : Reach R a b) (q : Reach (rev R) c b) : Reach R a c := by
  induction q with
  | refl => exact p
  | tail _ edge ih => exact ih (p.tail edge)

theorem reach_last (p : Reach R a b) (e : R b c) : Strict R a c := by
  induction p generalizing c with
  | refl => exact ⟨_,e,.refl⟩
  | tail _ edge ih =>
    obtain ⟨u,d,v⟩ := ih edge
    exact ⟨u,d,v.tail e⟩

def later (x : Nat → Nat) (m : Int) := ∃ i, m = label (x (i+1))

theorem label_zero (n : Nat) (h : label n = 1) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    unfold label at h
    rw [Nat.pow_succ] at h
    omega

theorem disjoint {x : Nat → Nat} (first : x 0 = 0) (new : ∀ i j, x i = x j → i = j)
    (det : Det R) (inj : ∀ i j, L i = L j → i = j)
    (weak : ∀ i, Trip R L (L (label (x i))) (L (label (x (i+1)))))
    {q : X} (f : Reach R (L 1) q) (b : Strict (rev R) (L 1) q) : False := by
  obtain ⟨u,e,p⟩ := b
  have loop := reach_last (back_and_forth f p) (show R u (L 1) from e)
  have cont : Continues R L (later x) := by
    rintro _ ⟨i,rfl⟩
    exact .inl ⟨_,⟨i+1,rfl⟩,weak (i+1)⟩
  have t := weak 0
  rw [first] at t
  have h : later x 1 := only_visits inj (strict_only det cont (.inl ⟨_,⟨0,rfl⟩,t⟩) loop)
  obtain ⟨i,y⟩ := h
  exact Nat.succ_ne_zero i (new _ 0 ((label_zero _ y.symm).trans first.symm))

end Before

#print axioms Before.disjoint

/- A finite-stage construction. The stream can repeat entries, have gaps
   or stop yielding new values. No decision about its range is required. -/
namespace Before
abbrev Stream := Nat → Option Nat

def fresh (e : Stream) (t : Nat) : Bool :=
  match e t with
  | none => false
  | some n => (List.range t).all fun i => e i != some n

def count (e : Stream) : Nat → Nat
  | 0 => 0
  | t+1 => if fresh e t then count e t + 1 else count e t

def listed (e : Stream) (i n : Nat) : Prop :=
  ∃ t, e t = some n ∧ fresh e t = true ∧ count e t = i

theorem fresh_iff {e : Stream} {n t : Nat} (h : e t = some n) :
    fresh e t = true ↔ ∀ i, i < t → e i ≠ some n := by
  simp [fresh,h]

theorem range (e : Stream) (n : Nat) :
    (∃ i, listed e i n) ↔ ∃ t, e t = some n := by
  constructor
  · rintro ⟨_,t,h,_⟩
    exact ⟨t,h⟩
  · rintro ⟨t,h⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases small : ∃ i, i < t ∧ e i = some n
      · obtain ⟨i,lt,eq⟩ := small
        exact ih i lt eq
      · exact ⟨_,t,h,(fresh_iff h).mpr (fun i lt eq => small ⟨i,lt,eq⟩),rfl⟩

theorem increases (e : Stream) {s t : Nat} (h : s ≤ t) : count e s ≤ count e t := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [count]
    split <;> omega

theorem strictIncrease (e : Stream) {s t : Nat} (h : s < t) (hs : fresh e s = true) :
    count e s < count e t := by
  have := increases e h
  rw [count,ite_eq_left hs] at this
  exact this

theorem lower (e : Stream) (t i : Nat) (hi : count e t = i+1) : ∃ m, listed e i m := by
  induction t with
  | zero => simp [count] at hi
  | succ t ih =>
    rw [count] at hi
    split at hi
    · rename_i ok
      cases eq : e t with
      | none => simp [fresh,eq] at ok
      | some m => exact ⟨m,t,eq,ok,Nat.succ.inj hi⟩
    · exact ih hi

theorem source {x : Nat → Nat} {e : Stream} (first : x 0 = 0)
    (distinct : ∀ i j, x i = x j → i = j)
    (disjoint : ∀ t j, e t ≠ some (x j)) : Data x (listed e) := by
  refine ⟨first,distinct,?_,?_,?_,?_⟩
  · rintro i m n ⟨t,et,ft,ct⟩ ⟨s,es,fs,cs⟩
    have st : s = t := by
      by_cases a : s < t
      · have := strictIncrease e a fs
        omega
      by_cases b : t < s
      · have := strictIncrease e b ft
        omega
      omega
    subst s
    exact Option.some.inj (et.symm.trans es)
  · rintro i j n ⟨t,et,ft,ct⟩ ⟨s,es,fs,cs⟩
    have u := (fresh_iff et).mp ft
    have v := (fresh_iff es).mp fs
    have st : s = t := by
      by_cases a : s < t
      · exact (u s a es).elim
      by_cases b : t < s
      · exact (v t b et).elim
      omega
    subst s
    exact ct.symm.trans cs
  · rintro i _ ⟨t,_,_,ct⟩
    exact lower e t i ct
  · rintro _ j ⟨t,et,_⟩
    exact disjoint t j et

end Before

#print axioms Before.range
#print axioms Before.source
namespace Before

/-- From a stream disjoint from x, through both evaluator specifications
    and local wire semantics, to exact sets of all signed main-line visits. -/
theorem exact_visits {X : Type} {x : Nat → Nat} {e : Stream}
    {R : X → X → Prop} {L : Int → X} (first : x 0 = 0)
    (distinct : ∀ i j, x i = x j → i = j) (apart : ∀ t j, e t ≠ some (x j))
    (c : Cycle x (listed e) R L) :
    Every R (L 1) ∧ Every (rev R) (L 1) ∧
      (∀ m, Reach R (L 1) (L m) ↔ ∃ i, m = label (x i)) ∧
      (∀ m, Strict (rev R) (L 1) (L m) ↔ ∃ t n, e t = some n ∧ m = label n) := by
  have d := source first distinct apart
  refine ⟨(c.all_iterates d).1,(c.all_iterates d).2,c.forward_hits d,fun m => ?_⟩
  rw [c.backward_hits d]
  constructor
  · rintro ⟨i,n,h,p⟩
    obtain ⟨t,s⟩ := (range e n).mp ⟨i,h⟩
    exact ⟨t,n,s,p⟩
  · rintro ⟨t,n,s,p⟩
    obtain ⟨i,h⟩ := (range e n).mpr ⟨t,s⟩
    exact ⟨i,n,h,p⟩

end Before

#print axioms Before.exact_visits
