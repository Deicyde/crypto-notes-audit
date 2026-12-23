import Shared.Complexity.Definitions.WordRAM
import Std
/-! A universal fixed program when the position on a prearranged stream is free. -/
open Complexity.WordRAM
namespace StreamAudit
def lookup : Program :=
  [.length 0, .const 1 1, .op .sub 3 0 2, .jumpIfZero 3 12, .input 4 2,
   .jumpIfZero 4 10, .draw 5, .op .sub 5 5 2, .jumpIfZero 5 10, .jumpIfZero 6 6,
   .op .add 2 2 1, .jumpIfZero 6 2, .draw 5, .op .sub 5 5 0, .print 5]

def tape (d : Nat) : Nat → (List Nat → Nat) → List Nat
  | 0, f => [d + f []]
  | k+1, f => tape (d+1) k (fun x => f (0::x)) ++ d :: tape (d+1) k (fun x => f (1::x))

def IsBit (f : List Nat → Nat) := ∀ x, f x ≤ 1

theorem tags {d k : Nat} {f : List Nat → Nat} (hf : IsBit f) :
    ∀ u ∈ tape d k f, d ≤ u ∧ u ≤ d+k+1 := by
  induction k generalizing d f with
  | zero =>
    intro u hu
    simp [tape] at hu
    have := hf []
    omega
  | succ k ih =>
    intro u hu
    simp only [tape,List.mem_append,List.mem_cons] at hu
    rcases hu with h|h|h
    · have := ih (d := d+1) (f := fun x => f (0::x)) (fun _ => hf _) u h
      omega
    · omega
    · have := ih (d := d+1) (f := fun x => f (1::x)) (fun _ => hf _) u h
      omega

theorem tape_size (d k : Nat) (f : List Nat → Nat) : (tape d k f).length + 1 = 2^(k+1) := by
  induction k generalizing d f with
  | zero => rfl
  | succ k ih =>
    have h := ih (d+1) (fun x => f (0::x))
    have h' := ih (d+1) (fun x => f (1::x))
    simp only [tape,List.length_append,List.length_cons]
    rw [Nat.pow_succ _ (k+1)]
    omega

variable {w n i b t j : Nat} {x r rest l : List Nat} {c : Config w}

def step (x : List Nat) (c : Config w) : Config w :=
  match lookup[c.pc]? with
  | some instr => instr.exec x c
  | none => c

-- The sole input instruction is number four, with zero-based numbering.
def reads (w : Nat) (x r : List Nat) : Nat → Nat
  | 0 => 0
  | t+1 => reads w x r t + if (lookup.run w x r t).pc = 4 then 1 else 0

theorem next (w : Nat) (x r : List Nat) (t : Nat) :
    lookup.run w x r (t+1) = step x (lookup.run w x r t) := rfl

def Finishes (x : List Nat) (b j : Nat) (c : Config w) : Prop :=
  ∀ r t, lookup.run w x r t = c → ∃ T, lookup.Outputs w x r [b] T ∧ reads w x r T = reads w x r t + j

theorem forward {k : Nat} (cost : (if c.pc = 4 then 1 else 0) + k = j)
    (h : Finishes x b k (step x c)) : Finishes x b j c := by
  intro r t e
  obtain ⟨T,out,rd⟩ := h r (t+1) (by rw [next,e])
  exact ⟨T,out,by rw [rd,reads,e,Nat.add_assoc,cost]⟩

theorem done (pc : c.pc = 15) (out : c.output = [b]) : Finishes x b 0 c := by
  intro r t e
  exact ⟨t, by rw [Program.Outputs,e,pc,out]; exact ⟨Nat.le_refl 15,rfl⟩, rfl⟩

structure At (c : Config w) (pc n i : Nat) (tape : List Nat) : Prop where
  loc : c.pc = pc
  len : c.reg 0 = BitVec.ofNat w n
  one : c.reg 1 = BitVec.ofNat w 1
  pos : c.reg 2 = BitVec.ofNat w i
  zero : c.reg 6 = 0
  stream : c.stream = tape
  out : c.output = []

theorem diff {a b : Nat} (lt : b < a) (room : a < 2^w) :
    BitVec.ofNat w a - BitVec.ofNat w b ≠ BitVec.ofNat w 0 := by
  have h : BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a-b) := by
    conv => lhs; lhs; rw [← Nat.sub_add_cancel (Nat.le_of_lt lt),BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  intro e
  have eq := congrArg BitVec.toNat (h.symm.trans e)
  simp [Nat.mod_eq_of_lt (show a-b < 2^w by omega)] at eq
  omega

set_option maxHeartbeats 1000000
macro "unroll" : tactic =>
  `(tactic| simp [step, lookup, Instr.exec, Config.assign, Op.eval, *])


theorem increment (a : At c 10 n i rest)
    (h : ∀ c : Config w, At c 2 n (i+1) rest → Finishes x b j c) : Finishes x b j c := by
  obtain ⟨pc,len,one,pos,zero,stream,out⟩ := a
  refine forward (k:=j) ?_ ?_
  · unroll
  refine forward (k:=j) ?_ ?_
  · unroll
  apply h
  constructor <;> simp [step,lookup,Instr.exec,Config.assign,Op.eval,BitVec.ofNat_add, *]

theorem scan (a : At c 6 n i (l ++ i::rest)) (ok : ∀ u ∈ l, i < u ∧ u < 2^w)
    (h : ∀ c : Config w, At c 10 n i rest → Finishes x b j c) : Finishes x b j c := by
  induction l generalizing c with
  | nil =>
    obtain ⟨pc,len,one,pos,zero,stream,out⟩ := a
    refine forward (k:=j) ?_ ?_
    · unroll
    refine forward (k:=j) ?_ ?_
    · unroll
    refine forward (k:=j) ?_ ?_
    · unroll
    apply h
    constructor <;> unroll
  | cons u l ih =>
    obtain ⟨pc,len,one,pos,zero,stream,out⟩ := a
    obtain ⟨lt,room⟩ := ok u (by simp)
    have ne := diff lt room
    refine forward (k:=j) ?_ ?_
    · unroll
    refine forward (k:=j) ?_ ?_
    · unroll
    refine forward (k:=j) ?_ ?_
    · unroll
    refine forward (k:=j) ?_ ?_
    · unroll
    refine ih ?_ (fun y hy => ok y (by simp [hy]))
    constructor <;> unroll

theorem finish (a : At c 2 n n ((n+b)::rest)) (room : b < 2^w) : Finishes x b 0 c := by
  obtain ⟨pc,len,one,pos,zero,stream,out⟩ := a
  have dec : BitVec.ofNat w (n+b) - BitVec.ofNat w n = BitVec.ofNat w b := by
    rw [Nat.add_comm n b,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  refine forward (k:=0) ?_ ?_
  · unroll
  refine forward (k:=0) ?_ ?_
  · unroll
  refine forward (k:=0) ?_ ?_
  · unroll
  refine forward (k:=0) ?_ ?_
  · unroll
  refine forward (k:=0) ?_ ?_
  · unroll
  apply done
  · unroll
  · simp [step,lookup,Instr.exec,Config.assign,Op.eval,Nat.mod_eq_of_lt room, *]

theorem branch (a : At c 2 n i rest) (lt : i < n) (room : n+1 < 2^w)
    (bit : x[i]? = some b) (ok : b=0 ∨ b=1)
    {y : Nat}
    (left : b=0 → ∀ d : Config w, At d 10 n i rest → Finishes x y j d)
    (right : b=1 → ∀ d : Config w, At d 6 n i rest → Finishes x y j d) :
    Finishes x y (j+1) c := by
  obtain ⟨pc,len,one,pos,zero,stream,out⟩ := a
  have ne := diff lt (show n < 2^w by omega)
  have ni := Nat.mod_eq_of_lt (show i < 2^w by omega)
  have nz : BitVec.ofNat w 1 ≠ BitVec.ofNat w 0 := by
    intro e
    have := congrArg BitVec.toNat e
    simp [Nat.mod_eq_of_lt (show 1 < 2^w by omega)] at this
  refine forward (k:=j+1) ?_ ?_
  · unroll
  refine forward (k:=j+1) ?_ ?_
  · unroll
  refine forward (k:=j) ?_ ?_
  · unroll <;> omega
  refine forward (k:=j) ?_ ?_
  · unroll
  rcases ok with rfl|rfl
  · apply left rfl
    constructor <;> unroll
  · apply right rfl
    constructor <;> unroll

theorem go {f : List Nat → Nat} {s : List Nat} (hf : IsBit f)
    (a : At c 2 n i (tape i s.length f ++ rest))
    (size : i+s.length=n) (room : n+1 < 2^w)
    (bits : ∀ v ∈ s, v=0 ∨ v=1) (suffix : x.drop i = s) :
    Finishes x (f s) s.length c := by
  induction s generalizing c i f rest with
  | nil =>
    simp at size
    subst i
    apply finish (rest := rest) (n := n)
    · simpa [tape] using a
    · have := hf []
      omega
  | cons b s ih =>
    simp only [List.length_cons] at size a ⊢
    have bit : x[i]? = some b := by
      have h := congrArg List.head? suffix
      simpa using h
    have tail : x.drop (i+1) = s := by
      rw [← List.drop_drop,suffix]
      rfl
    rw [tape,List.append_assoc,List.cons_append] at a
    apply branch a (by omega) room bit (bits _ (by simp))
    · intro left c' a'
      subst b
      apply increment a'
      intro c'' a''
      exact ih (f:=fun x => f (0::x)) (fun _ => hf _) a'' (by omega)
        (fun v hv => bits v (by simp [hv])) tail
    · intro right c' a'
      subst b
      refine scan a' ?_ ?_
      · intro u hu
        obtain ⟨lower,upper⟩ := tags (d:=i+1) (k:=s.length) (f:=fun x => f (0::x)) (fun _ => hf _) u hu
        omega
      · intro c'' a''
        apply increment a''
        intro c''' a'''
        exact ih (f:=fun x => f (1::x)) (fun _ => hf _) a''' (by omega)
          (fun v hv => bits v (by simp [hv])) tail

theorem noData (w : Nat) (x r : List Nat) : lookup.UsesSpace w x r 0 := by
  intro t i _
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next]
    generalize lookup.run w x r t = c at *
    unfold step
    cases h : lookup[c.pc]? with
    | none => exact ih
    | some instr =>
      obtain ⟨idx, he⟩ := List.getElem?_eq_some_iff.1 h
      have hi : instr ∈ lookup := by rw [← he]; exact List.getElem_mem _
      simp [lookup] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ih

theorem lookup_reads (n w : Nat) (f : List Nat → Nat) (hf : IsBit f) (room : n+1 < 2^w) :
    ∃ r : List Nat, r.length+1=2^(n+1) ∧ ∀ x : List Nat, x.length=n →
      (∀ v ∈ x, v=0 ∨ v=1) → lookup.UsesSpace w x r 0 ∧
        ∃ T, lookup.Outputs w x r [f x] T ∧ reads w x r T = n := by
  let r := tape 0 n f
  refine ⟨r,tape_size _ _ _,?_⟩
  intro x hx bits
  refine ⟨noData w x r,?_⟩
  have a : At (lookup.run w x r 2) 2 n 0 (tape 0 x.length f ++ []) := by
    rw [List.append_nil,hx]
    constructor
    · rfl
    · change BitVec.ofNat w x.length = BitVec.ofNat w n
      rw [hx]
    all_goals rfl
  obtain ⟨T,out,count⟩ := go (x:=x) hf a (by omega) room bits rfl r 2 rfl
  exact ⟨T,out,by rw [count,hx]; exact Nat.zero_add n⟩

#check lookup_reads
#print axioms lookup_reads
end StreamAudit
