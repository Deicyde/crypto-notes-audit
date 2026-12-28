import Faces

namespace Audit208

def ones : (n : Nat) → Cube n
  | 0 => ()
  | n+1 => (true,ones n)

def sgn : (n : Nat) → Cube n → Int
  | 0, _ => 1
  | n+1, (b,x) => if b then -sgn n x else sgn n x

def atom : (n : Nat) → Cube n → Cube n → Int
  | 0, _, _ => 1
  | n+1, (a,r), (b,x) => if a = b then atom n r x else 0

/-- Value at the first fixed coordinate. Used only for codimension one. -/
def fixedBit : (n : Nat) → Cube n → Cube n → Bool
  | 0, _, _ => false
  | n+1, (b,m), (a,x) => if b then fixedBit n m x else a

theorem ones_wt (n : Nat) : wt n (ones n) = n := by
  induction n <;> simp [wt,ones, *] <;> omega

theorem wt_le (n : Nat) (m : Cube n) : wt n m ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    obtain ⟨b,m⟩ := m
    have := ih m
    cases b <;> simp [wt] <;> omega

theorem atom_dichotomy (n : Nat) (r x : Cube n) :
    (r = x ∧ atom n r x = 1) ∨ (r ≠ x ∧ atom n r x = 0) := by
  induction n with
  | zero => exact .inl ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,r⟩ := r
    obtain ⟨b,x⟩ := x
    cases a <;> cases b <;> simp [atom] <;> exact ih r x

theorem empty_alt (n : Nat) (m z : Cube n) : alt n (fun _ => 0) m z = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,m⟩ := m
    obtain ⟨a,z⟩ := z
    cases b <;> simp [alt,ih]

theorem atom_full (n : Nat) (r m z : Cube n) (hm : wt n m = n) :
    alt n (atom n r) m z = sgn n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨c,r⟩ := r
    obtain ⟨b,m⟩ := m
    obtain ⟨a,z⟩ := z
    have := wt_le n m
    cases b with
    | false => simp [wt] at hm; omega
    | true =>
      have h := ih r m z (by simp [wt] at hm; omega)
      cases c <;> simp [alt,atom,sgn,empty_alt,h]

theorem atom_face (n : Nat) (r m z : Cube n) (hm : wt n m + 1 = n) :
    alt n (atom n r) m z =
      if fixedBit n m r = fixedBit n m z then
        if fixedBit n m z then -sgn n r else sgn n r
      else 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨c,r⟩ := r
    obtain ⟨b,m⟩ := m
    obtain ⟨a,z⟩ := z
    cases b with
    | false =>
      have h := atom_full n r m z (by simpa [wt] using hm)
      cases a <;> cases c <;> simp [fixedBit,alt,atom,sgn,empty_alt,h]
    | true =>
      have h := ih r m z (by simp [wt] at hm; omega)
      cases c <;> simp [fixedBit,alt,atom,sgn,empty_alt,h]
        <;> cases fixedBit n m r <;> cases fixedBit n m z <;> simp

def total (f : Fin 5 → Int) : Int := f 0 + f 1 + f 2 + f 3 + f 4
def table (n : Nat) (r : Fin 5 → Cube n) (x : Cube n) : Int := total fun i => atom n (r i) x

def two (b : Fin 5 → Bool) : Prop := total (fun i => if b i then 1 else 0) = 2
def balanced : (n : Nat) → (Fin 5 → Cube n) → Prop
  | 0, _ => True
  | n+1, r => two (fun i => (r i).1) ∧ balanced n (fun i => (r i).2)

structure Good (n : Nat) (r : Fin 5 → Cube n) : Prop where
  distinct : ∀ i j, r i = r j → i = j
  even : ∀ i, sgn n (r i) = 1
  columns : balanced n r

def first (i : Fin 5) : Bool := decide (i.val = 1 ∨ i.val = 2)

def rows : (k : Nat) → Fin 5 → Cube (k+4)
  | 0, i =>
    match i.val with
    | 0 => zeros 4
    | 1 => (true,false,true,false,())
    | 2 => (true,false,false,true,())
    | 3 => (false,true,true,false,())
    | _ => (false,true,false,true,())
  | 1, i =>
    match i.val with
    | 0 => zeros 5
    | 1 => (true,true,false,false,false,())
    | 2 => (false,true,true,false,false,())
    | 3 => (true,false,true,true,true,())
    | _ => (false,false,false,true,true,())
  | k+2, i => (first i,first i,rows k i)

theorem rows_good : ∀ k, Good (k+4) (rows k)
  | 0 => by
    constructor
    · decide +kernel
    · decide +kernel
    · simp only [balanced,two]; decide +kernel
  | 1 => by
    constructor
    · decide +kernel
    · decide +kernel
    · simp only [balanced,two]; decide +kernel
  | k+2 => by
    have h := rows_good k
    constructor
    · intro i j e
      exact h.distinct i j (congrArg (fun x : Cube (k+2+4) => x.2.2) e)
    · intro i
      change (if first i then -(if first i then -sgn (k+4) (rows k i) else sgn (k+4) (rows k i))
        else (if first i then -sgn (k+4) (rows k i) else sgn (k+4) (rows k i))) = 1
      rw [h.even]
      cases first i <;> decide
    · have t : two first := by unfold two; decide +kernel
      exact ⟨t,t,h.columns⟩

theorem selected (n : Nat) (r : Fin 5 → Cube n) (hb : balanced n r)
    (m : Cube n) (hm : wt n m + 1 = n) : two (fun i => fixedBit n m (r i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨b,m⟩ := m
    cases b with
    | false => exact hb.1
    | true => exact ih _ hb.2 m (by simp [wt] at hm; omega)

theorem table_boolean (n : Nat) (r : Fin 5 → Cube n) (h : Good n r) (x : Cube n) :
    table n r x = 0 ∨ table n r x = 1 := by
  have atom_bit (i : Fin 5) := atom_dichotomy n (r i) x
  have disjoint (i j : Fin 5) (ne : i ≠ j) : atom n (r i) x = 0 ∨ atom n (r j) x = 0 := by
    rcases atom_bit i with a | a
    · rcases atom_bit j with b | b
      · exact False.elim (ne (h.distinct i j (a.1.trans b.1.symm)))
      · exact .inr b.2
    · exact .inl a.2
  have bits (i : Fin 5) : atom n (r i) x = 0 ∨ atom n (r i) x = 1 := by
    rcases atom_bit i with a | a
    · exact .inr a.2
    · exact .inl a.2
  have hb := bits 0
  have hc := bits 1
  have hd := bits 2
  have he := bits 3
  have hf := bits 4
  have d01 := disjoint 0 1 (by decide)
  have d02 := disjoint 0 2 (by decide)
  have d03 := disjoint 0 3 (by decide)
  have d04 := disjoint 0 4 (by decide)
  have d12 := disjoint 1 2 (by decide)
  have d13 := disjoint 1 3 (by decide)
  have d14 := disjoint 1 4 (by decide)
  have d23 := disjoint 2 3 (by decide)
  have d24 := disjoint 2 4 (by decide)
  have d34 := disjoint 3 4 (by decide)
  simp only [table,total]
  omega

#print axioms ones_wt
#print axioms wt_le
#print axioms atom_dichotomy
#print axioms empty_alt
#print axioms atom_full
#print axioms atom_face
#print axioms rows_good
#print axioms selected
#print axioms table_boolean
end Audit208
