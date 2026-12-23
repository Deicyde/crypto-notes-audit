import CircuitSyntax

namespace PaperCircuit.Exact
variable {m s t : Nat}

def wide (s : Nat) (g : Gate m) : Bool :=
  match g with
  | .binary .. => false
  | .query args => decide (args.length = s)

def sources (g : Gate m) : List (Fin m) :=
  match g with
  | .binary _ i j => [i,j]
  | .query args => args

def calls (s : Nat) : {m : Nat} → Circuit m → Nat
  | _, .out _ => 0
  | _, .step g r => calls s r + if wide s g then 1 else 0

def other (s : Nat) : {m : Nat} → Circuit m → Nat
  | _, .out _ => 0
  | _, .step g r => other s r + if wide s g then 0 else g.cost

theorem decompose (d : Circuit m) (s : Nat) :
    d.cost = (s+1)*calls s d + other s d := by
  induction d with
  | out => simp [Circuit.cost, calls, other]
  | step g r ih =>
    rw [Circuit.cost,calls,other,ih,Nat.mul_add]
    cases g with
    | binary => simp [wide]; omega
    | query args =>
      by_cases w : args.length = s <;> simp [wide, w, Gate.cost] <;> omega

#print axioms decompose
end PaperCircuit.Exact

namespace PaperCircuit.Exact
variable {m s : Nat}

def question (g : Gate m) (x : Wires m) : List Bool := (sources g).map x

def asked (s : Nat) (g : Gate m) (x : Wires m) : List (List Bool) :=
  if wide s g then [question g x] else []

def questions (s : Nat) (A : Oracle) : {m : Nat} → Circuit m → Wires m → List (List Bool)
  | _, .out _, _ => []
  | _, .step g r, x =>
      questions s A r (push (g.eval A x) x) ++ asked s g x

theorem question_length (d : Circuit m) (A : Oracle) (x : Wires m) :
    (questions s A d x).length = calls s d := by
  induction d with
  | out => rfl
  | step g r ih =>
    rw [questions, List.length_append, ih, calls]
    cases h : wide s g <;> simp [asked,h]

theorem gate_nonwide (g : Gate m) (A B : Oracle) (x : Wires m)
    (off : ∀ q : List Bool, q.length ≠ s → A q = B q) (nw : wide s g ≠ true) :
    g.eval A x = g.eval B x := by
  cases g with
  | binary => rfl
  | query args =>
    simp only [wide] at nw
    exact off (args.map x) (by simpa using nw)

theorem gate_wide (g : Gate m) (A : Oracle) (x : Wires m) (w : wide s g = true) :
    g.eval A x = A (question g x) := by
  cases g with
  | binary => contradiction
  | query => rfl

/-- A deterministic trace survives any change to length-s questions
that do not occur in its transcript. -/
theorem same_run (d : Circuit m) (A B : Oracle) (x : Wires m)
    (off : ∀ q : List Bool, q.length ≠ s → A q = B q)
    (on : ∀ q ∈ questions s A d x, A q = B q) :
    questions s A d x = questions s B d x ∧ d.eval A x = d.eval B x := by
  induction d with
  | out => exact ⟨rfl,rfl⟩
  | step g r ih =>
    rw [questions] at on
    have first : g.eval A x = g.eval B x := by
      by_cases w : wide s g = true
      · rw [gate_wide g A x w, gate_wide g B x w]
        exact on _ (List.mem_append_right _ (by simp [asked,w]))
      · exact gate_nonwide g A B x off w
    obtain ⟨trace,output⟩ := ih (push (g.eval A x) x)
      (fun q h => on q (List.mem_append_left _ h))
    rw [questions,questions,Circuit.eval,Circuit.eval,← first,trace,output]
    exact ⟨rfl,rfl⟩

#print axioms same_run
end PaperCircuit.Exact

/-!
# Finite union bound with tags

The enumeration can contain repetitions. Only distinct descriptions
contribute to the count, each using a fixed c-bit tag.
-/
namespace PaperCircuit.Exact
open FiniteCounts FiniteUnion
variable {α β : Type} {m n c : Nat}

def vectors (h : Nat) : List (Bits h) := (words h []).map read

theorem vectors_length (h : Nat) : (vectors h).length = 2^h := by
  rw [vectors, List.length_map, words_length]

theorem vectors_all (a : Bits m) : a ∈ vectors m :=
  List.mem_map.mpr ⟨List.ofFn a,(all_words m _).mpr List.length_ofFn,list_read a⟩

theorem vectors_nodup (m : Nat) : (vectors m).Nodup := by
  refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ (words_nodup _ _))
  intro a b ha hb ne eq
  exact ne (read_inj ((all_words _ _).mp ha) ((all_words _ _).mp hb) eq)

theorem support_list (l : List β) : ∃ k : List β, k.Nodup ∧ ∀ a, a ∈ k ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp,fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨k,nd,h⟩ := ih
    by_cases mem : a ∈ k
    · refine ⟨k,nd,fun b => ?_⟩
      rw [List.mem_cons]
      exact ⟨fun m' => Or.inr ((h b).mp m'), fun p => p.elim (fun eq => eq ▸ mem) ((h b).mpr)⟩
    · exact ⟨a::k,List.nodup_cons.mpr ⟨mem,nd⟩,fun b => by simp [h]⟩

theorem filter_union (X : List α) (p q : α → Bool) :
    (X.filter (fun x => p x || q x)).length ≤ (X.filter p).length + (X.filter q).length := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [hp,hq] <;> omega

theorem union_sum (X : List α) (L : List β) (f : β → α → Bool) (M : Nat)
    (bound : ∀ b ∈ L, M*(X.filter (f b)).length ≤ X.length) :
    M*(X.filter (fun x => L.any (fun b => f b x))).length ≤ L.length*X.length := by
  induction L with
  | nil =>
    have none : X.filter (fun _ => false) = [] := by
      induction X <;> simp_all
    simp [none]
  | cons b bs ih =>
    have first := bound b List.mem_cons_self
    have tail := ih (fun y h => bound y (List.mem_cons_of_mem _ h))
    simp only [List.any_cons, List.length_cons, Nat.succ_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left M (filter_union X (f b) (fun x => bs.any (fun z => f z x))))
    rw [Nat.mul_add, Nat.add_comm]
    exact Nat.add_le_add tail first

/-- If every individual candidate wins on at most a 2^-(c+n) fraction
of inputs, the entire list wins on at most a 2^-n fraction. -/
theorem union_bound (X : List α) (L : List β) (f : β → α → Bool)
    (code : β → List Bool) (inj : Function.Injective code) (size : ∀ b, (code b).length = c)
    (bound : ∀ b ∈ L, 2^(c+n)*(X.filter (f b)).length ≤ X.length) :
    (X.filter (fun x => L.any (fun b => f b x))).length * 2^n ≤ X.length := by
  obtain ⟨k,nd,same⟩ := support_list L
  have encoded : (k.map code).Nodup :=
    List.pairwise_map.mpr (nd.imp (fun ne eq => ne (inj eq)))
  have inside : k.map code ⊆ words c [] := by
    intro w hw
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hw
    exact (all_words _ _).mpr (size b)
  have few := encoded.length_le_of_subset inside
  rw [List.length_map,words_length] at few
  have ext (x : α) : L.any (fun b => f b x) = k.any (fun b => f b x) := by
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    simp only [same]
  have ub := union_sum X k f (2^(c+n)) (fun b h => bound b ((same b).mp h))
  have total := Nat.le_trans ub (Nat.mul_le_mul_right X.length few)
  rw [Nat.pow_add,Nat.mul_assoc] at total
  rw [List.filter_congr (fun x _ => ext x),Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_left total (Nat.two_pow_pos _)

#print axioms union_bound
end PaperCircuit.Exact

namespace Amplify
open ProbeBound FiniteUnion

variable {R t : Nat}

def replace (a : Table R t) (r : Fin R) (x : Bits t) : Table R t :=
  fun z => if z.1 = r then x z.2 else a z

end Amplify

namespace Amplify
open ProbeBound FiniteUnion

variable {α : Type} {R t : Nat}

def pick (fallback : Fin R) (used : List (Fin R)) : Fin R :=
  ((List.finRange R).find? fun r => decide (r ∉ used)).getD fallback

theorem pick_fresh (fallback : Fin R) (used : List (Fin R)) (lt : used.length < R) :
    pick fallback used ∉ used := by
  unfold pick
  cases h : (List.finRange R).find? (fun r => decide (r ∉ used)) with
  | none =>
    have all : List.finRange R ⊆ used := by
      intro r hr
      exact Classical.byContradiction (fun no =>
        List.find?_eq_none.mp h r hr (decide_eq_true no))
    have le := (List.nodup_finRange R).length_le_of_subset all
    rw [List.length_finRange] at le
    omega
  | some r =>
    exact of_decide_eq_true (List.find?_some (p := fun i => decide (i ∉ used)) h)

end Amplify

namespace Amplify
open ProbeBound FiniteUnion
variable {α β : Type} {R t : Nat}

def pairs (l : List α) (choices : α → List β) : List (α × β) :=
  l.flatMap fun a => (choices a).map fun x => (a,x)

theorem pairs_mem (l : List α) (choices : α → List β) (p : α × β) :
    p ∈ pairs l choices ↔ p.1 ∈ l ∧ p.2 ∈ choices p.1 := by
  constructor
  · intro mem
    obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    exact ⟨ha,hx⟩
  · rintro ⟨ha,hx⟩
    exact List.mem_flatMap.mpr ⟨p.1,ha,List.mem_map.mpr ⟨p.2,hx,rfl⟩⟩

theorem pairs_nodup {l : List α} {k : List β} (hl : l.Nodup) (hk : k.Nodup) :
    (pairs l (fun _ => k)).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun _ _ => ?_, ?_⟩
  · exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun h e => h (congrArg Prod.snd e)) hk)
  · refine List.Pairwise.imp ?_ hl
    intro a b neq x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact neq (congrArg Prod.fst eq)

theorem pairs_length (l : List α) (k : List β) :
    (pairs l (fun _ => k)).length = l.length*k.length := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    unfold pairs at *
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

end Amplify

/-!
# The two kinds of exposure

Each run on row r computes a target address y from that row. The target
is a separate oracle bit F(y). The trial may probe both the inner table
and the outer F addresses anywhere it chooses.
-/

namespace Maximum
open FiniteUnion Classical

structure Experiment (α : Type) (R t : Nat) where
  inner : Fin R → α → List (Fin R)
  outer : Fin R → α → List (Bits t)
  row : α → Fin R → Bits t
  win : Fin R → α → Bool
  set : α → Fin R → Bits t → α
  flip : α → Bits t → α
  shortRows : ∀ u a, (inner u a).length ≤ t
  shortF : ∀ u a, (outer u a).length ≤ t
  read_set : ∀ a r x, row (set a r x) r = x
  undo : ∀ a r x, set (set a r x) r (row a r) = a
  twice : ∀ a y, flip (flip a y) y = a
  stable_row : ∀ a r u x, u ≠ r → r ∉ inner u a →
    inner u (set a r x) = inner u a ∧ outer u (set a r x) = outer u a ∧
    row (set a r x) u = row a u ∧ win u (set a r x) = win u a
  stable_flip : ∀ a r y, y ∉ outer r a →
    inner r (flip a y) = inner r a ∧ outer r (flip a y) = outer r a ∧
    row (flip a y) r = row a r ∧
    win r (flip a y) = (if row a r = y then !(win r a) else win r a)

end Maximum

/-!
# The transcript before one selected input

A run records each selected row, the other rows touched by its probes,
all outer addresses queried, and the one outer address whose answer
determines the target. Earlier tests stay fixed when editing a fresh
inner row or flipping a fresh outer bit.
-/

namespace Maximum
open FiniteUnion Amplify Classical

structure History (R t : Nat) where
  touched : List (Fin R)
  exposed : List (Bits t)
  passed : Bool

namespace Experiment
variable {α : Type} {R t : Nat} (E : Experiment α R t) (fallback : Fin R)

def run (a : α) : Nat → History R t
  | 0 => ⟨[],[],true⟩
  | i+1 =>
    let h := run a i
    let r := pick fallback h.touched
    ⟨r :: (E.inner r a ++ h.touched), E.row a r :: (E.outer r a ++ h.exposed),
      h.passed && E.win r a⟩

theorem space (i : Nat) (a : α) :
    (E.run fallback a i).touched.length ≤ i*(t+1) ∧
    (E.run fallback a i).exposed.length ≤ i*(t+1) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    let r := pick fallback (E.run fallback a i).touched
    have h₁ := E.shortRows r a
    have h₂ := E.shortF r a
    simp only [run, List.length_cons, List.length_append, Nat.succ_mul i (t+1)]
    unfold r at h₁ h₂
    omega

theorem set_unchanged (a : α) (i : Nat) (r : Fin R) (x : Bits t)
    (fresh : r ∉ (E.run fallback a i).touched) :
    E.run fallback (E.set a r x) i = E.run fallback a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let u := pick fallback (E.run fallback a i).touched
    change r ∉ u :: (E.inner u a ++ (E.run fallback a i).touched) at fresh
    have old : r ∉ (E.run fallback a i).touched :=
      fun m => fresh (List.mem_cons_of_mem _ (List.mem_append_right _ m))
    have neq : u ≠ r := fun e => fresh (List.mem_cons.mpr (Or.inl e.symm))
    have miss : r ∉ E.inner u a :=
      fun m => fresh (List.mem_cons_of_mem _ (List.mem_append_left _ m))
    obtain ⟨inner,outer,row,win⟩ := E.stable_row a r u x neq miss
    rw [run, run, ih old]
    unfold u at inner outer row win
    rw [inner,outer,row,win]

theorem flip_unchanged (a : α) (i : Nat) (y : Bits t)
    (fresh : y ∉ (E.run fallback a i).exposed) :
    E.run fallback (E.flip a y) i = E.run fallback a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let u := pick fallback (E.run fallback a i).touched
    change y ∉ E.row a u :: (E.outer u a ++ (E.run fallback a i).exposed) at fresh
    have old : y ∉ (E.run fallback a i).exposed :=
      fun m => fresh (List.mem_cons_of_mem _ (List.mem_append_right _ m))
    have neq : E.row a u ≠ y := fun e => fresh (List.mem_cons.mpr (Or.inl e.symm))
    have miss : y ∉ E.outer u a :=
      fun m => fresh (List.mem_cons_of_mem _ (List.mem_append_left _ m))
    obtain ⟨inner,outer,row,win⟩ := E.stable_flip a u y miss
    rw [ite_eq_right neq] at win
    rw [run, run, ih old]
    unfold u at inner outer row win
    rw [inner,outer,row,win]

def select (i : Nat) (a : α) : Fin R := pick fallback (E.run fallback a i).touched
def target (i : Nat) (a : α) := E.row a (E.select fallback i a)
def stage (i : Nat) (a : α) := E.win (E.select fallback i a) a
def update (i : Nat) (a : α) (x : Bits t) := E.set a (E.select fallback i a) x

theorem prior (i : Nat) (room : (i+1)*(t+1) ≤ R) (a : α) (x : Bits t) :
    E.run fallback (E.update fallback i a x) i = E.run fallback a i := by
  apply E.set_unchanged
  have lim := (E.space fallback i a).1
  rw [Nat.succ_mul i (t+1)] at room
  exact pick_fresh _ _ (by omega)

theorem same_pick (i : Nat) (room : (i+1)*(t+1) ≤ R) (a : α) (x : Bits t) :
    E.select fallback i (E.update fallback i a x) = E.select fallback i a := by
  unfold select
  rw [E.prior fallback i room]

theorem set_target (i : Nat) (room : (i+1)*(t+1) ≤ R) (a : α) (x : Bits t) :
    E.target fallback i (E.update fallback i a x) = x := by
  rw [target, E.same_pick fallback i room]
  exact E.read_set _ _ _

def swap (i : Nat) (p : α × Bits t) : α × Bits t :=
  (E.update fallback i p.1 p.2, E.target fallback i p.1)

theorem involution (i : Nat) (room : (i+1)*(t+1) ≤ R) (p : α × Bits t) :
    E.swap fallback i (E.swap fallback i p) = p := by
  rcases p with ⟨a,x⟩
  have same := E.same_pick fallback i room a x
  change (E.update fallback i (E.update fallback i a x) (E.target fallback i a),
    E.target fallback i (E.update fallback i a x)) = _
  rw [E.set_target fallback i room]
  unfold update at same ⊢
  rw [same]
  exact Prod.ext (E.undo _ _ _) rfl

theorem swap_injective (i : Nat) (room : (i+1)*(t+1) ≤ R) :
    Function.Injective (E.swap fallback i) := by
  intro x y e
  have eq := congrArg (E.swap fallback i) e
  rw [E.involution fallback i room, E.involution fallback i room] at eq
  exact eq

theorem passed (a : α) (i : Nat) (all : ∀ r, E.win r a = true) :
    (E.run fallback a i).passed = true := by
  induction i with
  | zero => rfl
  | succ i ih => simp [run, ih, all]

end Experiment
end Maximum
