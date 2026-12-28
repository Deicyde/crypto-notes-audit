import Std

namespace SwitchedRing

-- A turn by z is the z-th power of the winding generator.
inductive Move where
  | turn (z : Int)
  | flip

-- Start two markers at the same angle, one on each copy. Store the
-- unreduced third coordinates in order of current copy (zero, then one).
structure Pair where
  angle : Int
  active : Int
  idle : Int

def step (d : Int) (p : Pair) : Move → Pair
  | .turn z => ⟨(p.angle + z) % d, p.active + (p.angle + z) / d, p.idle⟩
  | .flip => if p.angle = 1 then ⟨p.angle, p.idle, p.active⟩ else p

def value (d : Int) (p : Pair) := p.angle + d * (p.active + p.idle)

def amount : Move → Int
  | .turn z => z
  | .flip => 0

theorem one_step (d : Int) (p : Pair) (x : Move) :
    value d (step d p x) = value d p + amount x := by
  cases x with
  | flip =>
    simp only [step, amount]
    split <;> simp [value, Int.add_comm]
  | turn z =>
    simp only [value, step, amount, Int.mul_add]
    have h := Int.emod_add_mul_ediv (p.angle + z) d
    omega

def turns (w : List Move) := (w.map amount).sum

theorem whole_word (d : Int) (p : Pair) (w : List Move) :
    value d (w.foldl (step d) p) = value d p + turns w := by
  induction w generalizing p with
  | nil => simp [turns]
  | cons x w ih =>
    rw [List.foldl_cons, ih, one_step]
    simp [turns, Int.add_assoc]

theorem core_winding (d n : Int) (w : List Move)
    (a : (w.foldl (step d) ⟨0,0,0⟩).angle = 0)
    (b : n ∣ (w.foldl (step d) ⟨0,0,0⟩).active)
    (c : n ∣ (w.foldl (step d) ⟨0,0,0⟩).idle) :
    d*n ∣ turns w := by
  obtain ⟨u,hu⟩ := b
  obtain ⟨v,hv⟩ := c
  have h := whole_word d ⟨0,0,0⟩ w
  simp only [value, a, hu, hv, Int.zero_add, Int.mul_zero, ← Int.mul_add] at h
  exact ⟨u+v, by rw [Int.mul_assoc]; exact h.symm⟩

structure Point where
  i : Int
  zero : Bool
  t : Int

def act (d : Int) (p : Point) : Move → Point
  | .turn z => ⟨(p.i + z) % d, p.zero, p.t + (if p.zero then (p.i+z)/d else 0)⟩
  | .flip => if p.i = 1 then ⟨p.i, !p.zero, p.t⟩ else p

def witness (d : Int) : List Move := [.turn 1, .flip, .turn d, .flip, .turn (-1)]

theorem stabilizer (d : Int) (hd : 1 < d) :
    (witness d).foldl (act d) ⟨0,true,0⟩ = ⟨0,true,0⟩ ∧ turns (witness d) = d := by
  have h : (1 : Int) % d = 1 := Int.emod_eq_of_lt (by decide) hd
  have k : (1 : Int) / d = 0 := Int.ediv_eq_zero_of_lt (by decide) hd
  constructor
  · simp [witness, act, h, k]
  · simp [witness, turns, amount]
    <;> omega

#print axioms one_step
#print axioms whole_word
#print axioms core_winding
#print axioms stabilizer
end SwitchedRing
