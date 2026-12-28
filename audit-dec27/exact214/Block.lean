import Std

/- Finite test of one four-row block. Column names 0,1,2,3 denote x,y,u,v.
   A target is a sorted list with one entry per copy of a variable.
   The polynomial coefficient recursion consumes equal copies only once. -/
namespace Blocks214

abbrev Names := List Nat
def all : Names := [0,1,2,3]
def a (r i : Nat) : Int := match r,i with
  | _,0 => 1
  | 0,1 => 1
  | 1,1 => -1
  | 2,2 | 3,2 | 2,3 => 1
  | 3,3 => -1
  | _,_ => 0

def choices : Names → List Names
  | [] => [[]]
  | x::xs => let sets := choices xs
             sets ++ sets.map (x :: ·)

def remove : Names → Names → Option Names
  | [],t => some t
  | i::is,t => if t.contains i then remove is (t.erase i) else none

def coeff : Names → Names → Int
  | [],t => if t.isEmpty then 1 else 0
  | r::rs,t => (all.map fun i =>
      if t.contains i then a r i * coeff rs (t.erase i) else 0).sum

def determinant : Names → Names → Int
  | [],is => if is.isEmpty then 1 else 0
  | r::rs,is => (is.zipIdx.map fun p =>
      (-1)^p.2 * a r p.1 * determinant rs (is.erase p.1)).sum

def successful (rows cols t : Names) : Bool :=
  rows.length == cols.length && determinant rows cols != 0 &&
    match remove cols t with
    | none => false
    | some rem => coeff (all.filter (fun i => !(rows.contains i))) rem != 0

def works (rows t : Names) : Bool :=
  (choices all).any fun cols => successful rows cols t

def pure : Names := [0,0,0,0]
def full : Names := [0,1,2,3]

theorem split_size :
    (choices all).all (fun rows =>
      (!(works rows pure) || decide (rows.length ≤ 1)) &&
      (!(works rows full) || decide (2 ≤ rows.length))) = true := by decide +kernel

theorem no_common :
    (choices all).any (fun rows => works rows pure && works rows full) = false := by decide +kernel

theorem examples :
    determinant all all = 4 ∧
    successful [] [] pure = true ∧ successful [1,3] [1,3] full = true := by decide +kernel

/- From the single-block dichotomy, any fixed row choice that works on one
   of the two targets per block identifies the entire binary target string. -/
def reads (sizes : Nat → Nat) (i : Nat) := decide (2 ≤ sizes i)

theorem identifies {sizes : Nat → Nat} {choice : Nat → Bool} {t : Nat}
    (ok : ∀ i, i < t → if choice i then 2 ≤ sizes i else sizes i ≤ 1) :
    ∀ i, i < t → reads sizes i = choice i := by
  intro i hi
  have p := ok i hi
  unfold reads
  cases h : choice i <;> simp [h] at p ⊢ <;> omega

theorem distinguish {sizes : Nat → Nat} {a b : Nat → Bool} {t : Nat}
    (u : ∀ i, i < t → if a i then 2 ≤ sizes i else sizes i ≤ 1)
    (v : ∀ i, i < t → if b i then 2 ≤ sizes i else sizes i ≤ 1) :
    ∀ i, i < t → a i = b i := by
  intro i hi
  exact (identifies u i hi).symm.trans (identifies v i hi)

#print axioms split_size
#print axioms no_common
#print axioms examples
#print axioms identifies
#print axioms distinguish
end Blocks214
