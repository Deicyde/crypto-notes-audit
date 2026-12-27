import Machine

namespace RangeAvoidance.Stack

abbrev Oracle := List Bool → Bool
abbrev Bits (n : Nat) := Fin n → Bool
abbrev Table (m : Nat) := Bits m → Bool

variable {t m s z k : Nat}

/-- The two constants occupy addresses zero and one. -/
def wires (tag : Bits t) (m : Nat) : List Nat :=
  List.ofFn (fun i => (tag i).toNat) ++ List.ofFn (fun i : Fin m => i.val + 2)

def ops (p z : Nat) : List Nat :=
  List.replicate p 1 ++ (List.replicate p 2 ++ (List.replicate z 2 ++ [3]))

def word (z : Nat) (tag : Bits t) (x : Bits m) : List Bool :=
  List.replicate z false ++ (List.ofFn tag ++ List.ofFn x)

theorem inputs (tag : Bits t) (x : Bits m) :
    (wires tag m).map (fun i => (false :: true :: List.ofFn x).getD i false) =
      List.ofFn tag ++ List.ofFn x := by
  rw [wires, List.map_append, List.map_ofFn, List.map_ofFn]
  congr 2
  · funext i
    simp only [Function.comp_apply]
    cases tag i <;> rfl
  · funext i
    simp [Function.comp_apply, List.getD_eq_getElem?_getD, i.isLt]

theorem push (A : Oracle) (a : List Nat) (mem stack args : List Bool) (rest : List Nat) :
    run A (List.replicate a.length 1) (stack,args,mem,a ++ rest) =
      ((a.map fun i => mem.getD i false).reverse ++ stack,args,mem,rest) := by
  induction a generalizing stack with
  | nil => rfl
  | cons i a ih =>
    rw [List.length_cons, List.replicate_succ]
    change run A (List.replicate a.length 1) (mem.getD i false :: stack,args,mem,a ++ rest) = _
    rw [ih,List.map_cons,List.reverse_cons,List.append_assoc]
    rfl

theorem pop (A : Oracle) (stack args : List Bool) (rest : List Bool × List Nat) :
    run A (List.replicate stack.length 2) (stack,args,rest) = ([],stack.reverse ++ args,rest) := by
  induction stack generalizing args with
  | nil => rfl
  | cons b v ih =>
    rw [List.length_cons, List.replicate_succ]
    change run A (List.replicate v.length 2) (v,b :: args,rest) = _
    rw [ih,List.reverse_cons,List.append_assoc]
    rfl

theorem underflow (A : Oracle) (n : Nat) (args : List Bool) (rest : List Bool × List Nat) :
    run A (List.replicate n 2) ([],args,rest) = ([],List.replicate n false ++ args,rest) := by
  induction n generalizing args with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change run A (List.replicate n 2) ([],false :: args,rest) = _
    rw [ih, List.replicate_succ', List.append_assoc]
    rfl

theorem lookup (A : Oracle) (tag : Bits t) (x : Bits m) (z : Nat) (pad : Nat) (rest : List Nat) :
    result A (ops (t+m) z ++ List.replicate pad 0) (wires tag m ++ rest) (List.ofFn x) =
      A (word z tag x) := by
  have h₁ : (wires tag m).length = t + m := by simp [wires]
  have h₂ : (List.ofFn tag ++ List.ofFn x).reverse.length = t + m := by simp [Nat.add_comm]
  unfold result ops word
  rw [run_append, run_idle, run_append, ← h₁, push, inputs, List.append_nil,
      h₁, run_append, ← h₂, pop, List.reverse_reverse, List.append_nil, run_append, underflow]
  rfl

theorem short (tag : Bits t) (m z s : Nat) (few : t + m ≤ s + 1) (room : 2*(t + m) + z ≤ 4*s) :
    (ops (t+m) z).length ≤ 4*s+1 ∧ (∀ op ∈ ops (t+m) z, op < 20) ∧
    (wires tag m).length ≤ s+1 ∧ (∀ i ∈ wires tag m, i < m+s+2) := by
  refine ⟨by simp [ops]; omega, ?_, by simpa [wires] using few, ?_⟩
  · intro op h
    simp [ops] at h
    omega
  · intro i h
    simp only [wires,List.mem_append,List.mem_ofFn] at h
    rcases h with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · cases tag j <;> simp [Bool.toNat] <;> omega
    · omega

theorem list_inj {n : Nat} {f g : Bits n} (h : List.ofFn f = List.ofFn g) : f = g := by
  funext i
  have eq := congrArg (fun l => l.getD i.val false) h
  simpa [List.getD_eq_getElem?_getD, i.isLt] using eq

theorem word_inj {a b : Bits t} {x y : Bits m} (eq : word z a x = word z b y) :
    a = b ∧ x = y := by
  have h := List.append_cancel_left (as := List.replicate z false) eq
  have p := List.append_inj h (by simp)
  exact ⟨list_inj p.1, list_inj p.2⟩

/-- All bounded digit lists, with the zero padding supplied by the source's digit lemma. -/
def Outside (H : Oracle → Table m) (s : Nat) : Prop :=
  ∀ (B : Oracle) (p a : List Nat), p.length ≤ 4*s+1 → (∀ op ∈ p, op < 20) →
    a.length ≤ s+1 → (∀ i ∈ a, i < m+s+2) →
    ∃ pad rest : Nat, H B ≠ fun x => result B
      (p ++ List.replicate pad 0) (a ++ List.replicate rest 0) (List.ofFn x)

theorem forbidden {H : Oracle → Table m} (h : Outside H s) (B : Oracle)
    (tag : Bits t) (few : t+m ≤ s+1) (room : 2*(t+m) + z ≤ 4*s) :
    H B ≠ fun x => B (word z tag x) := by
  obtain ⟨hp,hv,ha,hi⟩ := short tag m z s few room
  obtain ⟨pad,rest,miss⟩ := h B _ _ hp hv ha hi
  simpa only [lookup] using miss

/-- Modify only the designated subcube of the k-bit oracle block. -/
theorem write_block (A : Oracle) (menu : Bits t → Table m) (z : Nat) :
    ∃ B : Oracle, (∀ w, B w ≠ A w → ∃ i x, w = word z (i : Bits t) (x : Bits m)) ∧
      ∀ i x, B (word z i x) = menu i x := by
  classical
  let hit (w : List Bool) := ∃ (i : Bits t) (x : Bits m), w = word z i x
  let val (w : List Bool) := ∃ (i : Bits t) (x : Bits m), w = word z i x ∧ menu i x = true
  let B (w : List Bool) := if hit w then decide (val w) else A w
  refine ⟨B, ?_, ?_⟩
  · intro w hw
    by_cases hw' : hit w
    · exact hw'
    · exact False.elim (hw (by simp [B,hw']))
  · intro i x
    have yes : hit (word z i x) := ⟨i,x,rfl⟩
    rw [show B (word z i x) = decide (val (word z i x)) from by simp [B,yes]]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨j,y,e,h⟩
      obtain ⟨rfl,rfl⟩ := word_inj e
      exact h
    · exact fun h => ⟨i,x,rfl,h⟩

theorem avoid_menu {H : Oracle → Table m} (h : Outside H s)
    (A : Oracle) (menu : Bits t → Table m)
    (few : t+m ≤ s+1) (lower : t+m ≤ k) (upper : k+(t+m) ≤ 4*s) :
    ∃ B : Oracle, (∀ w, w.length ≠ k → B w = A w) ∧ ∀ i, H B ≠ menu i := by
  let z := k - (t+m)
  obtain ⟨B,same,writes⟩ := write_block A menu z
  refine ⟨B, ?_, ?_⟩
  · intro w len
    by_cases eq : B w = A w
    · exact eq
    obtain ⟨i,x,rfl⟩ := same _ eq
    exact False.elim (len (by simp [word,z]; omega))
  · intro i
    have miss := forbidden (z := z) h B i few (by unfold z; omega)
    rw [show (fun x => B (word z i x)) = menu i from funext (writes i)] at miss
    exact miss

/-- Uniform sensitivity of the selected table, at every starting oracle. -/
theorem change {H : Oracle → Table m} (h : Outside H s) (A : Oracle)
    (few : m ≤ s+1) (lower : m ≤ k) (upper : k+m ≤ 4*s) :
    ∃ B : Oracle, (∀ w, w.length ≠ k → B w = A w) ∧ H B ≠ H A := by
  obtain ⟨B,same,diff⟩ := avoid_menu (t := 0) (k := k) h A (fun _ => H A)
    (by omega) (by omega) (by omega)
  exact ⟨B,same,diff (fun _ => false)⟩

/-- The new oracle can preserve every answer available to circuits of budget s. -/
theorem above_budget {H : Oracle → Table m} (h : Outside H s) (A : Oracle)
    (hm : m ≤ s) (hs : 0 < s) (menu : Bits (s-m) → Table m) :
    ∃ B : Oracle, (∀ w, w.length ≤ s → B w = A w) ∧ ∀ i, H B ≠ menu i := by
  obtain ⟨B,same,diff⟩ := avoid_menu (k := 3*s) h A menu (by omega) (by omega) (by omega)
  exact ⟨B,fun w len => same w (by omega),diff⟩

#print axioms inputs
#print axioms push
#print axioms pop
#print axioms underflow
#print axioms lookup
#print axioms short
#print axioms word_inj
#print axioms forbidden
#print axioms write_block
#print axioms avoid_menu
#print axioms change
#print axioms above_budget

end RangeAvoidance.Stack
