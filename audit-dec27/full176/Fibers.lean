import Std

/-! At one vertex list each crossing edge once and each loop twice.
The two occurrences may look up independent addresses in the same table. -/
namespace Full176
abbrev Table (E A : Type) := E → A → Bool
variable {E A : Type}

/-- Group loop ports first in pairs. Port order is immaterial to parity. -/
def ports : List E → List E → List E
  | [], cross => cross
  | e :: l, cross => e :: e :: ports l cross

def read (y : Table E A) : List E → (Nat → A) → Bool
  | [], _ => false
  | e :: p, a => y e (a 0) ^^ read y p (fun i => a (i+1))

def Same (p : List E) (y z : Table E A) : Prop :=
  ∀ a, read y p a = read z p a

def delta (y z : Table E A) : Table E A := fun e a => y e a ^^ z e a

def Flat (p : List E) (d : Table E A) (o : A) : Prop := ∀ e ∈ p, ∀ a, d e a = d e o

theorem linear (p : List E) (y z : Table E A) (a : Nat → A) :
    read (delta y z) p a = (read y p a ^^ read z p a) := by
  induction p generalizing a with
  | nil => rfl
  | cons e p ih =>
    simp only [read,ih,delta]
    generalize y e (a 0) = u
    generalize z e (a 0) = v
    generalize read y p (fun i => a (i+1)) = r
    generalize read z p (fun i => a (i+1)) = s
    cases u <;> cases v <;> cases r <;> cases s <;> decide

/-- Constancy for all port choices implies constancy of each edge table
in the difference, even for a repeated edge. -/
theorem separate (p : List E) (d : Table E A) (o : A) (b : Bool)
    (h : ∀ a, read d p a = b) : Flat p d o := by
  induction p generalizing b with
  | nil => simp [Flat]
  | cons e p ih =>
    let cons (a : A) (t : Nat → A) : Nat → A := fun i =>
      match i with
      | 0 => a
      | i+1 => t i
    have split (a : A) (t : Nat → A) : (d e a ^^ read d p t) = b := h (cons a t)
    intro f mem a
    rcases List.mem_cons.mp mem with rfl | tail
    · have eq := (split a (fun _ => o)).trans (split o (fun _ => o)).symm
      exact Bool.xor_left_inj.mp eq
    · have fixed (t : Nat → A) : read d p t = read d p (fun _ => o) :=
        Bool.xor_right_inj.mp ((split o t).trans (split o (fun _ => o)).symm)
      exact ih _ fixed f tail a

theorem insensitive (p : List E) (d : Table E A) (o : A) (flat : Flat p d o) (a : Nat → A) :
    read d p a = read d p (fun _ => o) := by
  induction p generalizing a with
  | nil => rfl
  | cons e p ih =>
    have tail : Flat p d o := fun f hf => flat f (List.mem_cons_of_mem _ hf)
    simp only [read,flat e List.mem_cons_self (a 0),ih tail]

theorem same_iff (p : List E) (y z : Table E A) (o : A) :
    Same p y z ↔ Flat p (delta y z) o ∧ read (delta y z) p (fun _ => o) = false := by
  constructor
  · intro h
    have zero (a) : read (delta y z) p a = false := by rw [linear,h a]; simp
    exact ⟨separate p _ o false zero,zero _⟩
  · rintro ⟨flat,zero⟩ a
    have eq := (insensitive p _ o flat a).trans zero
    rw [linear] at eq
    simpa using eq

theorem cancel (l c : List E) (d : Table E A) (o : A) :
    read d (ports l c) (fun _ => o) = read d c (fun _ => o) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [ports,read,ih]

theorem flat_ports (l c : List E) (d : Table E A) (o : A) :
    Flat (ports l c) d o ↔ Flat l d o ∧ Flat c d o := by
  induction l with
  | nil => simp [ports,Flat]
  | cons e l ih =>
    simp only [Flat,ports,List.forall_mem_cons] at *
    rw [ih]
    simp [and_assoc]

/-- Two tables agree on all numbered equations exactly when they agree on
all crossing sums and all loop vectors normalized by a reference entry. -/
theorem full_iff (l c : List E) (y z : Table E A) (o : A) :
    Same (ports l c) y z ↔ Same c y z ∧ Flat l (delta y z) o := by
  rw [same_iff _ _ _ o,same_iff c _ _ o,flat_ports,cancel]
  simp [and_assoc,and_comm]

def normal (y : Table E A) (o : A) : Table E A := fun e a => y e a ^^ y e o

theorem normal_iff (l : List E) (y z : Table E A) (o : A) :
    Flat l (delta y z) o ↔ ∀ e ∈ l, normal y o e = normal z o e := by
  unfold Flat
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  rw [funext_iff]
  apply forall_congr'
  intro a
  unfold normal delta
  cases y e a <;> cases z e a <;> cases y e o <;> cases z e o <;> decide

/-- Independently set every normalized loop vector without changing the
restricted equations. The loop predicate can be shared by every vertex. -/
theorem extend {V : Type} (loop : E → Prop) (cross : V → List E)
    (separateEdges : ∀ v, ∀ e ∈ cross v, ¬loop e)
    (y W : Table E A) (o : A) (base : ∀ e, loop e → W e o = false) :
    ∃ z : Table E A, (∀ v, Same (cross v) y z) ∧ ∀ e, loop e → normal z o e = W e := by
  classical
  let z : Table E A := fun e => if loop e then W e else y e
  have fixed (p : List E) (away : ∀ e ∈ p, ¬loop e) : Same p y z := by
    induction p with
    | nil => exact fun _ => rfl
    | cons e p ih =>
      intro a
      have tail := ih fun f mem => away f (List.mem_cons_of_mem e mem)
      have eq : z e = y e := by simp [z,away e List.mem_cons_self]
      simp only [read,eq,tail _]
  refine ⟨z,fun v => fixed _ (separateEdges v),fun e he => ?_⟩
  funext a
  simp [normal,z,he,base e he]

#print axioms extend
#print axioms linear
#print axioms separate
#print axioms insensitive
#print axioms same_iff
#print axioms cancel
#print axioms flat_ports
#print axioms full_iff
#print axioms normal_iff
end Full176
