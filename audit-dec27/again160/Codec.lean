import Std

/- Standalone transcription of the preorder codec in Shared/Complexity/Definitions/Encoding.
   The outermost formula is a pair of a binder list and a list of literal lists.
   Each binder stores its Boolean first. Each literal stores its name first. -/
namespace Canonical
inductive Tree where
  | nil
  | node (a b : Tree)
namespace Tree

def word : Tree → List Bool
  | nil => [false]
  | node a b => true :: (word a ++ word b)

def bit (b : Bool) := if b then node nil nil else nil

def spine {α : Type} (f : α → Tree) : List α → Tree
  | [] => nil
  | a :: l => node (f a) (spine f l)

def digits (x : Nat) := (List.range (x.log2 + 1)).map x.testBit
def name (x : Nat) := spine bit (digits x)
def charge (x : Nat) := x.log2 + 1 + ((digits x).filter (· == true)).length
def entry (x : Nat) (b : Bool) := 4 + 2*(charge x + b.toNat)
def quant (q : Bool × Nat) := node (bit q.1) (name q.2)
def lit (l : Nat × Bool) := node (name l.1) (bit l.2)
def cost (c : List (Nat × Bool)) := 2 + (c.map fun l => entry l.1 l.2).sum

theorem spine_length {α : Type} (f : α → Tree) (xs : List α) :
    (spine f xs).word.length = 1 + (xs.map fun x => 1 + (f x).word.length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [spine, word, List.length_cons, List.length_append,
      List.map_cons, List.sum_cons, ih]; omega

theorem digits_length (d : List Bool) :
    (spine bit d).word.length = 1 + 2*(d.length + (d.filter (· == true)).length) := by
  induction d with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [spine, word, bit, ih] <;> omega

theorem name_length (x : Nat) : (name x).word.length = 1 + 2*charge x := by
  rw [name, digits_length]
  simp [charge, digits]

theorem quant_length (q : Bool × Nat) : 1 + (quant q).word.length = entry q.2 q.1 := by
  rcases q with ⟨b,x⟩
  cases b <;> simp [quant, bit, word, name_length, entry] <;> omega

theorem lit_length (l : Nat × Bool) : 1 + (lit l).word.length = entry l.1 l.2 := by
  rcases l with ⟨x,b⟩
  cases b <;> simp [lit, bit, word, name_length, entry] <;> omega

theorem formula_length (qs : List (Bool × Nat)) (cs : List (List (Nat × Bool))) :
    (node (spine quant qs) (spine (spine lit) cs)).word.length =
      3 + (qs.map fun q => entry q.2 q.1).sum + (cs.map fun c => cost c).sum := by
  have hc (c : List (Nat × Bool)) : 1 + (spine lit c).word.length = cost c := by
    simp only [spine_length, lit_length, cost]
    omega
  simp only [word, List.length_cons, List.length_append, spine_length quant,
    spine_length (spine lit), quant_length, hc]
  omega

theorem entry_bound {x h : Nat} (hx : x ≤ 2^h) (b : Bool) :
    2 * x.log2 + 6 ≤ entry x b ∧ entry x b ≤ 4*h+10 := by
  have u : x.log2 ≤ h := by
    by_cases z : x = 0
    · simp [z]
    · have t : 0 < 2^h := Nat.pow_pos (by decide)
      have : x.log2 < h+1 := (Nat.log2_lt z).mpr (by rw [Nat.pow_succ]; omega)
      omega
  have v := List.length_filter_le (fun a : Bool => a == true) (digits x)
  simp only [digits, List.length_map, List.length_range] at v
  cases b <;> simp [entry, charge, digits] at * <;> omega

def filler (r p w : Nat) (b : Bool) : List (Nat × Bool) := [(r,b),(p,true),(w,false)]

theorem sign_step (r p w : Nat) :
    cost (filler r p w true) = cost (filler r p w false) + 2 := by
  simp [filler, cost, entry]
  omega

theorem filler_bound {r p w h : Nat} (hh : 8 ≤ h)
    (rmax : r ≤ 2^h) (pmax : p ≤ 2^h) (wmax : w ≤ 2^h)
    (pmin : 2^(h-1) ≤ p) (wmin : 2^(h-1) ≤ w) (b : Bool) :
    4*h ≤ cost (filler r p w b) ∧ cost (filler r p w b) ≤ 16*h ∧
    cost (filler r p w b) % 2 = 0 := by
  have u : 0 < 2^(h-1) := Nat.pow_pos (by decide)
  have hp := (Nat.le_log2 (by omega : p ≠ 0)).mpr pmin
  have hw := (Nat.le_log2 (by omega : w ≠ 0)).mpr wmin
  have a := entry_bound rmax b
  have c := entry_bound pmax true
  have d := entry_bound wmax false
  simp only [cost, filler, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  refine ⟨by omega, by omega, ?_⟩
  unfold entry
  omega

#print axioms spine_length
#print axioms digits_length
#print axioms name_length
#print axioms quant_length
#print axioms lit_length
#print axioms formula_length
#print axioms entry_bound
#print axioms sign_step
#print axioms filler_bound
end Tree
end Canonical
