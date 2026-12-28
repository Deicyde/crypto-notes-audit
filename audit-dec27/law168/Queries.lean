import Std

/-! Bit oracles and uniform success counts. The Lean position recursion
below is from UniqueSink/UniqueSinks.lean at the audited pin (CC0). -/

namespace Law168
local notation "ℕ" => Nat

/-- The position of a binary string, in lexicographic order, among the strings of length below `d`. -/
def position : (d : ℕ) → List Bool → ℕ
  | d + 1, o :: σ => (if o then 2 ^ d else 1) + position d σ
  | _, _ => 0

/-- A total decoder, including ranks that are never returned by the construction. -/
def readRank : Nat → Nat → List Bool
  | 0, _ => []
  | d+1, j => if j = 0 then []
    else if j < 2^d then false :: readRank d (j-1)
    else true :: readRank d (j-2^d)

theorem rankBound {s : List Bool} {n : Nat} (short : s.length < n) :
    position n s + 1 < 2^n := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    have p := Nat.two_pow_pos n
    rw [Nat.pow_succ]
    cases s with
    | nil => change 0 + 1 < _; omega
    | cons b s =>
      have t := ih (s := s) (by simpa using short)
      rw [position]
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

theorem rankDecode {s : List Bool} {n : Nat} (short : s.length < n) :
    readRank n (position n s) = s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      have h : s.length < n := by simpa using short
      have bnd := rankBound h
      have p := Nat.two_pow_pos n
      cases b <;> rw [position,readRank] <;> simp only [Bool.false_eq_true,↓reduceIte]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, ih h]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, ih h]

theorem valueDecode {s : List Bool} {n w : Nat} (short : s.length < n) (low : w < 2^n) :
    readRank n ((2^n * position n s + w) / 2^n) = s := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt low,
    Nat.zero_add,rankDecode short]

abbrev Bits (r : Nat) := Fin r → Bool
def xor {r : Nat} (a b : Bits r) : Bits r := fun i => a i ^^ b i

theorem cancel {r : Nat} (a b : Bits r) : xor (xor a b) b = a := by
  funext i
  unfold xor
  cases a i <;> cases b i <;> rfl

theorem blank {r : Nat} (a : Bits r) : xor (fun _ => false) a = a := by
  funext i
  unfold xor
  cases a i <;> rfl

structure Registers (V : Type) (r s : Nat) where
  address : V
  scratch : Bits r
  target : Bits s

variable {V I : Type} {r s : Nat}

def query (a : V → Bits r) (x : Registers V r s) : Registers V r s :=
  {x with scratch := xor x.scratch (a x.address)}

def mix (d : V → Bits r → Bits s) (x : Registers V r s) : Registers V r s :=
  {x with target := xor x.target (d x.address x.scratch)}

theorem queryTwice (a : V → Bits r) (x : Registers V r s) : query a (query a x) = x := by
  simp [query,cancel]

theorem mixTwice (d : V → Bits r → Bits s) (x : Registers V r s) : mix d (mix d x) = x := by
  simp [mix,cancel]

def clean (v : V) (t : Bits s) : Registers V r s := ⟨v,fun _ => false,t⟩

/-- A full layer, with a fixed set of active registers. -/
def layer (on : I → Bool) (p : Registers V r s → Registers V r s) (x : I → Registers V r s) :=
  fun i => if on i then p (x i) else x i

theorem layerTwice (on : I → Bool) (p : Registers V r s → Registers V r s)
    (twice : ∀ x, p (p x) = x) (x : I → Registers V r s) :
    layer on p (layer on p x) = x := by
  funext i
  unfold layer
  split <;> simp [*]

/-- Two calls and an instance-independent permutation, initially clean.
The target answer can contain arbitrary bits. -/
theorem implement (a : V → Bits r) (b : V → Bits s) (d : V → Bits r → Bits s)
    (decodes : ∀ v, d v (a v) = b v)
    (on : I → Bool) (v : I → V) (t : I → Bits s) :
    layer on (query a) (layer on (mix d) (layer on (query a)
      (fun i => clean (v i) (t i)))) =
      (fun i => clean (v i) (if on i then xor (t i) (b (v i)) else t i)) := by
  funext i
  cases h : on i with
  | false => simp [layer,h]
  | true =>
    have e : ∀ c : Bits r, xor c c = fun _ => false :=
      fun c => by simpa only [blank] using cancel (fun _ => false) c
    simp [layer,h,query,mix,clean,blank,e,decodes]

/-- A uniform list of 2P possible inputs, with repetitions allowed. -/
def hits [DecidableEq V] (x : V) (sinks : List V) := sinks.count x

theorem growth (L : Nat) : L+1 ≤ 16^L := by
  induction L with
  | zero => decide
  | succ L ih => rw [Nat.pow_succ]; omega

theorem dimension (P h L n : Nat) (p : 0 < P) (u : 0 < h)
    (fit : 4*P*h*16^L ≤ n) : 4*(L+1) ≤ n := by
  have a := Nat.mul_le_mul_right h (show 4 ≤ 4*P by omega)
  have b := Nat.mul_le_mul_right (16^L) (show 4 ≤ 4*P*h by omega)
  have g := growth L
  omega

theorem zeroCalls [DecidableEq V] (sinks : List V) (P h L n : Nat)
    (len : sinks.length = 2*P) (p : 0 < P) (u : 0 < h) (l : 1 ≤ L)
    (fit : 4*P*h*16^L ≤ n) :
    ∃ x, 32 * sinks.length ≤ n * hits x sinks ∧ sinks.length < n * hits x sinks := by
  cases sinks with
  | nil => simp at len; omega
  | cons x xs =>
    refine ⟨x,?_⟩
    have a := Nat.le_mul_of_pos_right (4*P) u
    have b := Nat.mul_le_mul_right (16^L) a
    have c := Nat.mul_le_mul_left (4*P) (Nat.pow_le_pow_right (show 0 < 16 by decide) l)
    have g := Nat.le_mul_of_pos_right n (show 0 < hits x (x::xs) by
      simp [hits,List.count_cons_self])
    rw [Nat.pow_one] at c
    omega

/-- Numerators after clearing the common positive denominator
    n² (2 Q + 1)² in the printed schedules. -/
theorem overhead (n Q q L : Nat) (limit : q ≤ Q) (room : 4*(L+1) ≤ n) :
    n * ((2*(2*q)+1)^2 * (L+1)) ≤ n^2 * (2*Q+1)^2 := by
  have square := Nat.pow_le_pow_left (show 2*(2*q)+1 ≤ 2*(2*Q+1) by omega) 2
  rw [Nat.mul_pow] at square
  calc
    _ ≤ n * (2^2 * (2*Q+1)^2 * (L+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ square)
    _ = (n * (2*Q+1)^2) * (4*(L+1)) := by grind
    _ ≤ (n * (2*Q+1)^2) * n := Nat.mul_le_mul_left _ room
    _ = _ := by grind

#print axioms rankBound
#print axioms rankDecode
#print axioms valueDecode
#print axioms cancel
#print axioms blank
#print axioms queryTwice
#print axioms mixTwice
#print axioms layerTwice
#print axioms implement
#print axioms growth
#print axioms dimension
#print axioms zeroCalls
#print axioms overhead

end Law168
