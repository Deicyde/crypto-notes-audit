namespace Guard175
open Complexity
variable {n : ℕ}

def tables : List (Bool → Bool → Bool) :=
  (rows 4).map fun v a b => v (if a then if b then 3 else 2 else if b then 1 else 0)

theorem all_tables (f : Bool → Bool → Bool) : f ∈ tables := by
  let v : Row 4 := fun i => if i.val = 0 then f false false else if i.val = 1 then f false true
    else if i.val = 2 then f true false else f true true
  exact List.mem_map.mpr ⟨v, all_rows _, by funext a b; cases a <;> cases b <;> rfl⟩

theorem flat_len {α β : Type} (xs : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun x m => h x (List.mem_cons_of_mem _ m))) (h a (List.mem_cons_self ..))

def basis (n : ℕ) : List (Candidate n) :=
  (fun _ => false) :: (fun _ => true) :: List.ofFn (fun i : Fin (n+1) => fun x => x i)

def options (t : List (Candidate n)) : List (Candidate n) :=
  t.flatMap fun a => t.flatMap fun b => tables.map fun f x => f (a x) (b x)

theorem option_mem {t : List (Candidate n)} {a b : Candidate n} (ha : a ∈ t) (hb : b ∈ t)
    (f : Bool → Bool → Bool) : (fun x => f (a x) (b x)) ∈ options t :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨f,all_tables _,rfl⟩⟩⟩

theorem option_bound (t : List (Candidate n)) :
    (options t).length ≤ t.length * (t.length * 16) := by
  apply flat_len
  intro a _
  apply flat_len
  intro b _
  simp [tables,rows_length]

def tapes (n : ℕ) : ℕ → List (List (Candidate n))
  | 0 => [basis n]
  | k+1 => (tapes n k).flatMap fun t => (options t).map (· :: t)

theorem tape_len {k : ℕ} {t : List (Candidate n)} (mem : t ∈ tapes n k) :
    t.length = n+3+k := by
  induction k generalizing t with
  | zero =>
    obtain rfl := List.mem_singleton.mp mem
    simp [basis]
  | succ k ih =>
    obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    rw [List.length_cons, ih hu, Nat.add_assoc]

theorem tapes_bound (n s b : ℕ) (w : n+3+s ≤ 2^b) :
    (tapes n s).length ≤ (2^b * (2^b * 16))^s := by
  induction s with
  | zero => simp [tapes]
  | succ s ih =>
    rw [tapes, Nat.pow_succ]
    refine Nat.le_trans (flat_len _ _ _ ?_) (Nat.mul_le_mul_right _ (ih (by omega)))
    intro t mem
    rw [List.length_map]
    have h : t.length ≤ 2^b := by rw [tape_len mem]; omega
    exact Nat.le_trans (option_bound t) (Nat.mul_le_mul h (Nat.mul_le_mul_right 16 h))

def outputs (n s : ℕ) : List (Candidate n) := (tapes n s).flatMap id

theorem outputs_bound (n s b : ℕ) (w : n+3+s ≤ 2^b) :
    (outputs n s).length ≤ 2^((b+(b+4))*s+b) := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.pow_add, Nat.pow_add]
  refine Nat.le_trans (flat_len _ _ _ ?_) (Nat.mul_le_mul_right _ (tapes_bound n s b w))
  intro t mem
  rw [id, tape_len mem]
  exact w

abbrev Machine (n : ℕ) := Circuit (Fin (n+1)) Unit

def wire (C : Machine n) (s : Source (Fin (n+1)) C.size) : Candidate n :=
  fun x => match s with
  | .input i => x i
  | .const b => b
  | .gate j => C.value x j

def Known (C : Machine n) (k : ℕ) (t : List (Candidate n)) : Prop :=
  ∀ s, (∀ j, s = .gate j → j.val < k) → wire C s ∈ t

theorem start (C : Machine n) : Known C 0 (basis n) := by
  intro s h
  cases s with
  | input i =>
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  | const b =>
    cases b
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  | gate j => exact absurd (h j rfl) (Nat.not_lt_zero _)

theorem expand (C : Machine n) (j : Fin C.size) (x : Row (n+1)) :
    wire C (.gate j) x = (C.gate j).fn (fun i => wire C (C.arg j i) x) := by
  change C.value x j = _
  rw [Circuit.value]
  apply congrArg (C.gate j).fn
  funext i
  cases h : C.arg j i <;> rfl

theorem next_gate (C : Machine n) (binary : C.Over GateSet.binary) (j : Fin C.size)
    {t : List (Candidate n)} (known : Known C j.val t) : wire C (.gate j) ∈ options t := by
  let arg := fun i : ℕ => if h : i < (C.gate j).arity then C.arg j ⟨i,h⟩ else .const false
  have prev (i : ℕ) : wire C (arg i) ∈ t := by
    apply known
    intro u eq
    dsimp [arg] at eq
    split at eq
    · exact C.acyclic j _ u eq
    · contradiction
  let f := fun a b : Bool => (C.gate j).fn fun i => if i.val = 0 then a else b
  have eq : wire C (.gate j) = fun x => f (wire C (arg 0) x) (wire C (arg 1) x) := by
    funext x
    rw [expand]
    apply congrArg (C.gate j).fn
    funext i
    have bound : (C.gate j).arity ≤ 2 := binary j
    have e : i.val = 0 ∨ i.val = 1 := by omega
    rcases i with ⟨i,hi⟩
    change i = 0 ∨ i = 1 at e
    rcases e with rfl | rfl <;> simp [arg,hi]
  rw [eq]
  exact option_mem (prev 0) (prev 1) f

theorem simulate (C : Machine n) (binary : C.Over GateSet.binary) (k : ℕ) :
    ∃ t ∈ tapes n k, Known C k t := by
  induction k with
  | zero => exact ⟨basis n,List.mem_singleton_self _,start C⟩
  | succ k ih =>
    obtain ⟨t,mem,known⟩ := ih
    have step : ∃ g ∈ options t, ∀ j : Fin C.size, j.val = k → wire C (.gate j) = g := by
      by_cases h : k < C.size
      · let j : Fin C.size := ⟨k,h⟩
        refine ⟨_,next_gate C binary j known, ?_⟩
        intro u eq
        rw [show u = j from Fin.ext eq]
      · have bit := known (.const false) (by intros; contradiction)
        refine ⟨_,option_mem bit bit (fun a _ => a),?_⟩
        intro j e
        omega
    obtain ⟨g,hg,ok⟩ := step
    refine ⟨g :: t,List.mem_flatMap.mpr ⟨t,mem,List.mem_map.mpr ⟨g,hg,rfl⟩⟩,?_⟩
    intro s h
    by_cases new : ∃ j : Fin C.size, s = .gate j ∧ j.val = k
    · obtain ⟨j,rfl,hj⟩ := new
      exact List.mem_cons.mpr (Or.inl (ok j hj))
    apply List.mem_cons_of_mem
    apply known
    intro j eq
    have ne : j.val ≠ k := fun e => new ⟨j,eq,e⟩
    have le := h j eq
    omega

theorem all_outputs (g : Candidate n) {s : ℕ} (small : InSize .binary g s) :
    g ∈ outputs n s := by
  obtain ⟨C,binary,bound,eval⟩ := small
  obtain ⟨t,mem,known⟩ := simulate C binary s
  have eq : wire C (C.out ()) = g := by
    funext x
    have e := congrFun (congrFun eval x) ()
    refine Eq.trans ?_ e
    unfold Circuit.eval
    cases h : C.out () <;> rfl
  refine List.mem_flatMap.mpr ⟨t,mem,?_⟩
  rw [← eq]
  exact known _ (by intro j _; omega)

theorem forced (n s b : ℕ) (width : n+3+s ≤ 2^b) (room : (b+(b+4))*s+b < 2^n) :
    ∃ f : Row n → Bool,
      ProofSystems.ParityResolution.Refutation
        (ProofSystems.CNF.toLinear (side f true ++ side f false)) lines ∧
      Valid f (fun v => v 0) ∧
      (∀ x a, (∀ p, ¬ ParityInterpolation.SatisfiableAt (side f a) (put p x)) ↔ a = !(f x)) ∧
      ∀ g : Candidate n, InSize .binary g s → Valid f g →
        2^n ≤ free g (rows n) + ((b+(b+4))*s+b) := by
  obtain ⟨f,proof,guard,unique,hard⟩ := combined _ (outputs_bound n s b width) room
  exact ⟨f,proof,guard,unique,fun g small => hard g (all_outputs g small)⟩

#print axioms all_tables
#print axioms flat_len
#print axioms option_mem
#print axioms option_bound
#print axioms tape_len
#print axioms tapes_bound
#print axioms outputs_bound
#print axioms start
#print axioms expand
#print axioms next_gate
#print axioms simulate
#print axioms all_outputs
#print axioms forced
end Guard175

namespace Guard175
open Complexity
variable {n : ℕ}

def pin (p : Bool) (v : Row (n+1)) : Row (n+1) := put p (fun i => v i.succ)

theorem replay_pin (p : Bool) {k : ℕ} {t : List (Candidate n)} (mem : t ∈ tapes n k) :
    ∃ u ∈ tapes n k, ∀ g ∈ t, (fun x => g (pin p x)) ∈ u := by
  induction k generalizing t with
  | zero =>
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨basis n,List.mem_singleton.mpr rfl,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact List.mem_cons_self ..
    rcases List.mem_cons.mp hg with rfl | hg
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    cases i using Fin.cases with
    | zero =>
      cases p
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    | succ i =>
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_ofFn.mpr ⟨i.succ, by funext x; simp [pin,put]⟩
  | succ k ih =>
    obtain ⟨v,hv,ht⟩ := List.mem_flatMap.mp mem
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
    obtain ⟨u,hu,replay⟩ := ih hv
    have hg' : (fun x => g (pin p x)) ∈ options u := by
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hg
      obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
      exact option_mem (replay _ ha) (replay _ hb) f
    refine ⟨_ :: u,List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨_,hg',rfl⟩⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.mem_cons_self ..
    exact List.mem_cons_of_mem _ (replay _ ha)

theorem outputs_pin (p : Bool) {s : ℕ} {g : Candidate n} (mem : g ∈ outputs n s) :
    (fun v => g (pin p v)) ∈ outputs n s := by
  obtain ⟨t,ht,hg⟩ := List.mem_flatMap.mp mem
  obtain ⟨u,hu,h⟩ := replay_pin p ht
  exact List.mem_flatMap.mpr ⟨u,hu,h g hg⟩

theorem unstable {g : Candidate n} {L : ℕ} (room : L < 2^n)
    (hard : 2^n ≤ free g (rows n) + L) :
    ∃ x, g (put false x) = false ∧ g (put true x) = true := by
  apply Classical.byContradiction
  intro no
  have zero : (rows n).filter (follows g) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x _
    simpa [follows] using show ¬ (g (put false x) = false ∧ g (put true x) = true) from
       fun h => no ⟨x,h⟩
  unfold free at hard
  rw [zero,List.length_nil,Nat.zero_add] at hard
  exact Nat.not_le.mpr room hard

/-- The same example defeats both choices of fixed tie bit, even when all
    assignments supplied to the circuit are conventional total functions. -/
theorem strong (n s b : ℕ) (width : n+3+s ≤ 2^b) (room : (b+(b+4))*s+b < 2^n) :
    ∃ f : Row n → Bool,
      ProofSystems.ParityResolution.Refutation
        (ProofSystems.CNF.toLinear (side f true ++ side f false)) lines ∧
      Valid f (fun v => v 0) ∧
      (∀ x a, (∀ p, ¬ ParityInterpolation.SatisfiableAt (side f a) (put p x)) ↔ a = !(f x)) ∧
      ∀ g : Candidate n, InSize .binary g s → Valid f g →
        2^n ≤ free g (rows n) + ((b+(b+4))*s+b) ∧
        ∀ bit : Bool, ¬ (∀ v, ¬ ParityInterpolation.SatisfiableAt (side f true) v →
          ¬ ParityInterpolation.SatisfiableAt (side f false) v → g v = bit) := by
  obtain ⟨f,proof,guard,unique,hard⟩ := combined _ (outputs_bound n s b width) room
  refine ⟨f,proof,guard,unique,?_⟩
  intro g small valid
  have mem := all_outputs g small
  refine ⟨hard g mem valid,?_⟩
  intro bit tie
  have eq (x : Row n) (p : Bool) : g (pin (!bit) (put p x)) = f x := by
    have e : pin (!bit) (put p x) = put (!bit) x := by
      have h : (fun i : Fin n => put p x i.succ) = x := by funext i; simp [put]
      unfold pin
      rw [h]
    rw [e]
    exact fixed_tie f g bit valid tie x
  have ok : Valid f (fun v => g (pin (!bit) v)) := (valid_iff ..).mpr fun x => eq x (f x)
  obtain ⟨x,hf,ht⟩ := unstable room (hard _ (outputs_pin (!bit) mem) ok)
  rw [eq] at hf ht
  exact Bool.false_ne_true (hf.symm.trans ht)

#print axioms replay_pin
#print axioms outputs_pin
#print axioms unstable
#print axioms strong
end Guard175

namespace Guard175
open Complexity ParityInterpolation
variable {n : ℕ}

theorem guard_size (n : ℕ) : InSize .binary (fun v : Row (n+1) => v 0) 0 := by
  let C : Machine n :=
    { size := 0
      gate := Fin.elim0
      arg := fun j => Fin.elim0 j
      out := fun _ => .input 0
      acyclic := fun j => Fin.elim0 j }
  exact ⟨C,fun j => Fin.elim0 j, Nat.le_refl _,rfl⟩

def paired (f : Row n → Bool) (v : Row (n+1)) : Bool :=
  if v 0 then !(f (fun i => v i.succ)) else f (fun i => v i.succ)

theorem paired_put (f : Row n → Bool) (x : Row n) (q : Bool) :
    paired f (put q x) = if q then !(f x) else f x := by simp [paired,put]; rfl

def slice (q : Bool) (g : Candidate (n+1)) : Candidate n := fun v =>
  let x : Row n := fun i => v i.succ
  if q then !(g (put (!(v 0)) (put true x))) else g (put (v 0) (put false x))

theorem slice_valid {f : Row n → Bool} {g : Candidate (n+1)} (ok : Valid (paired f) g)
    (q : Bool) : Valid f (slice q g) := by
  rw [valid_iff] at ok ⊢
  intro x
  have h := ok (put q x)
  rw [paired_put] at h
  cases q <;> simp [slice,put] at h ⊢ <;> simp [h]

def both (g : Candidate (n+1)) (x : Row n) :=
  follows (slice false g) x && follows (slice true g) x

/-- The slice is chosen once per row, independently of the guard and f.
    If slice zero follows the guard, use slice one instead. The selected
    function is for counting only and need not be a small circuit. -/
def selectedSlice (g : Candidate (n+1)) : Candidate n := fun v =>
  slice (follows (slice false g) (fun i => v i.succ)) g v

theorem selected_put (g : Candidate (n+1)) (x : Row n) (p : Bool) :
    selectedSlice g (put p x) = slice (follows (slice false g) x) g (put p x) := by
  have e : (fun i : Fin n => put p x i.succ) = x := by funext i; simp [put]
  unfold selectedSlice
  rw [e]

theorem selected_valid {g : Candidate (n+1)} {f : Row n → Bool}
    (ok : Valid (paired f) g) : Valid f (selectedSlice g) := by
  rw [valid_iff]
  intro x
  rw [selected_put]
  exact (valid_iff ..).mp (slice_valid ok _) x

theorem follows_selected (g : Candidate (n+1)) :
    follows (selectedSlice g) = both g := by
  funext x
  change (!(selectedSlice g (put false x)) && selectedSlice g (put true x)) = _
  rw [selected_put, selected_put]
  change follows (slice (follows (slice false g) x) g) x = both g x
  unfold both
  cases h : follows (slice false g) x <;> simp [h]

theorem tie_pair (f : Row n → Bool) (g : Candidate (n+1)) (x : Row n)
    (h : both g x = true) (p : Bool) :
    let v := put p (put (f x == p) x)
    ¬ SatisfiableAt (side (paired f) true) v ∧
    ¬ SatisfiableAt (side (paired f) false) v ∧ g v = p := by
  dsimp only
  rw [sat, sat, paired_put]
  simp [both,follows,slice,put] at h
  cases e : f x <;> cases p <;> simp [h]

/-- On almost all pairs of rows a size-s interpolant must use both possible
    outputs on the two inputs where neither formula has a solution. -/
theorem paired_ties (n s b : ℕ) (width : n+4+s ≤ 2^b)
    (room : (b+(b+4))*s+b < 2^n) :
    ∃ f : Row n → Bool,
      ProofSystems.ParityResolution.Refutation
        (ProofSystems.CNF.toLinear (side (paired f) true ++ side (paired f) false)) lines ∧
      Valid (paired f) (fun v => v 0) ∧
      ∀ g : Candidate (n+1), InSize .binary g s → Valid (paired f) g →
        ∃ xs : List (Row n), xs.Nodup ∧ 2^n ≤ xs.length + ((b+(b+4))*s+b) ∧
          ∀ x ∈ xs, ∀ p : Bool,
            let v := put p (put (f x == p) x)
            ¬ SatisfiableAt (side (paired f) true) v ∧
            ¬ SatisfiableAt (side (paired f) false) v ∧ g v = p := by
  let out := outputs (n+1) s
  let gs := out.map selectedSlice
  have bound : gs.length ≤ 2^((b+(b+4))*s+b) := by
    rw [show gs = out.map selectedSlice from rfl, List.length_map]
    exact outputs_bound (n+1) s b width
  obtain ⟨f,hf⟩ := hard_table gs bound room
  refine ⟨f,three_lines _,guard_ok _,?_⟩
  intro g small ok
  have mem : selectedSlice g ∈ gs := List.mem_map.mpr ⟨g,all_outputs g small,rfl⟩
  have h := hf _ mem (selected_valid ok)
  rw [free, follows_selected] at h
  refine ⟨(rows n).filter (both g),(rows_distinct _).filter _,h,?_⟩
  exact fun x hx => tie_pair f g x (List.mem_filter.mp hx).2

#print axioms guard_size
#print axioms paired_put
#print axioms slice_valid
#print axioms selected_put
#print axioms selected_valid
#print axioms follows_selected
#print axioms tie_pair
#print axioms paired_ties
end Guard175
