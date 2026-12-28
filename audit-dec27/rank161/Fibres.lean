import Std

/- The incidence matrix in one sum fibre. The finite set of bits is abstract.
   Lists of test points represent vectors with entries in the two-element field. -/
namespace Fibre
variable {I : Type}
abbrev Mask (I : Type) := I → Bool

def Below (c x : Mask I) := ∀ i, c i = true → x i = true
def Down (D : Mask I → Prop) := ∀ c x, Below c x → D x → D c

theorem refl (x : Mask I) : Below x x := fun _ h => h
theorem trans {x y z : Mask I} (h : Below x y) (k : Below y z) : Below x z :=
  fun i v => k i (h i v)
theorem anti {x y : Mask I} (h : Below x y) (k : Below y x) : x = y := by
  funext i
  have a := h i
  have b := k i
  cases hx : x i <;> cases hy : y i <;> simp_all

open Classical in
noncomputable def bit (c x : Mask I) : Bool := decide (Below c x)

theorem yes {c x : Mask I} (h : Below c x) : bit c x = true := by
  simp [bit,h]
theorem no {c x : Mask I} (h : ¬Below c x) : bit c x = false := by
  simp [bit,h]

variable [DecidableEq I]

def flip (i : I) (x : Mask I) : Mask I := fun j => if j = i then !(x j) else x j
def drop (i : I) (c : Mask I) : Mask I := fun j => if j = i then false else c j
def twisted : List I → Mask I → Mask I
  | [], x => x
  | i :: l, x => flip i (twisted l x)

theorem drop_le (i : I) (c : Mask I) : Below (drop i c) c := by
  intro j
  by_cases e : j = i <;> simp [drop,e]

theorem split (i : I) (c x : Mask I) : Below c x ↔
    Below (drop i c) x ∧ (c i = true → x i = true) := by
  refine ⟨fun h => ⟨trans (drop_le i c) h,h i⟩, ?_⟩
  rintro ⟨p,q⟩ j
  by_cases e : j = i
  · exact e.symm ▸ q
  · simpa [drop,e] using p j

theorem flipped (i : I) (c x : Mask I) : Below (drop i c) (flip i x) ↔ Below (drop i c) x := by
  unfold Below
  apply forall_congr'
  intro j
  by_cases e : j = i <;> simp [drop,flip,e]

theorem change (i : I) (c x : Mask I) :
    bit c (flip i x) = (bit c x ^^ (c i && bit (drop i c) x)) := by
  have eq := split i c (flip i x)
  rw [flipped] at eq
  rw [show flip i x i = !(x i) by simp [flip]] at eq
  by_cases h : Below (drop i c) x
  · cases a : c i <;> cases b : x i <;> simp [bit,eq,split i c x,h,a,b]
  · rw [no (fun p => h (eq.mp p).1), no (fun p => h ((split i c x).mp p).1), no h]
    simp

noncomputable def moment (xs : List (Mask I)) (F : List I) (c : Mask I) : Bool :=
  xs.foldr (fun x a => bit c (twisted F x) ^^ a) false

theorem linear (xs : List (Mask I)) (i : I) (F : List I) (c : Mask I) :
    moment xs (i::F) c = (moment xs F c ^^ (c i && moment xs F (drop i c))) := by
  induction xs with
  | nil => simp [moment]
  | cons x xs ih =>
    unfold moment at ih ⊢
    rw [List.foldr_cons,ih]
    simp only [List.foldr_cons, twisted, change]
    generalize bit c (twisted F x) = a
    generalize bit (drop i c) (twisted F x) = b
    generalize List.foldr (fun x r => bit c (twisted F x) ^^ r) false xs = s
    generalize List.foldr (fun x r => bit (drop i c) (twisted F x) ^^ r) false xs = t
    cases a <;> cases b <;> cases s <;> cases t <;> cases c i <;> rfl

def Killed (A : Mask I → Prop) (xs : List (Mask I)) (F : List I) :=
  ∀ c, A c → moment xs F c = false

theorem twists {A : Mask I → Prop} (down : Down A) (xs : List (Mask I)) (F : List I) :
    Killed A xs F ↔ Killed A xs [] := by
  induction F with
  | nil => rfl
  | cons i F ih =>
    rw [← ih]
    constructor
    · intro h c hc
      have p := h c hc
      have t := h (drop i c) (down _ _ (drop_le i c) hc)
      rw [linear] at p t
      simp only [drop,ite_true, Bool.false_and, Bool.xor_false] at t
      simpa only [t,Bool.and_false,Bool.xor_false] using p
    · intro h c hc
      rw [linear,h _ hc,h _ (down _ _ (drop_le i c) hc)]
      simp

end Fibre

namespace Fibre

variable {I : Type} {D H : Mask I → Prop}

def both (D H : Mask I → Prop) (c : Mask I) := D c ∧ H c

theorem intersection (d : Down D) (h : Down H) : Down (both D H) :=
  fun c x e hx => ⟨d c x e hx.1,h c x e hx.2⟩

theorem maximal (xs : List (Mask I)) (ne : xs ≠ []) :
    ∃ c ∈ xs, ∀ x ∈ xs, Below c x → c = x := by
  induction xs with
  | nil => exact (ne rfl).elim
  | cons a xs ih =>
    by_cases empty : xs = []
    · subst xs
      exact ⟨a,by simp,fun x h _ => by simpa using (List.mem_singleton.mp h).symm⟩
    obtain ⟨c,hc,top⟩ := ih empty
    by_cases e : Below c a
    · refine ⟨a,by simp,fun x hx u => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      obtain rfl := top x hx (trans e u)
      exact anti u e
    · refine ⟨c,List.mem_cons_of_mem _ hc,fun x hx u => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (e u).elim
      exact top x hx u

variable [DecidableEq I]

theorem zero {xs : List (Mask I)} {c : Mask I} (nohit : ∀ x ∈ xs, ¬Below c x) :
    moment xs [] c = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (bit c a ^^ moment xs [] c) = false
    rw [no (nohit a (by simp)), ih (fun x hx => nohit x (List.mem_cons_of_mem _ hx))]
    rfl

theorem pivot {xs : List (Mask I)} {c : Mask I} (unique : xs.Nodup)
    (hc : c ∈ xs) (top : ∀ x ∈ xs, Below c x → c = x) : moment xs [] c = true := by
  induction xs with
  | nil => simp at hc
  | cons a xs ih =>
    obtain ⟨missing,tail⟩ := List.nodup_cons.mp unique
    change (bit c a ^^ moment xs [] c) = true
    rcases List.mem_cons.mp hc with rfl | hc
    · have nohit (x) (hx : x ∈ xs) (h : Below c x) : False :=
        missing ((top x (List.mem_cons_of_mem _ hx) h).symm ▸ hx)
      rw [yes (refl _),zero nohit]
      rfl
    · have nothere : ¬Below c a := fun h => missing (top a (by simp) h ▸ hc)
      rw [no nothere,ih tail hc (fun x hx => top x (List.mem_cons_of_mem _ hx))]
      rfl

/-- Deleting all rows outside the interval box does not change the
    annihilator on the columns of the fibre, even after reflections. -/
theorem same_kernel (d : Down D) (h : Down H) (F : List I) (xs : List (Mask I))
    (inside : ∀ x ∈ xs, D x) :
    Killed (both D H) xs F ↔ Killed H xs F := by
  rw [twists (intersection d h), twists h]
  refine ⟨fun vanish c hc => ?_,fun vanish c hc => vanish c hc.2⟩
  by_cases pos : D c
  · exact vanish c ⟨pos,hc⟩
  · exact zero fun x hx e => pos (d _ _ e (inside x hx))

/-- The surviving rows, restricted to the corresponding columns, give
    a square matrix with no nonzero vector in its kernel. -/
theorem nonsingular (d : Down D) (h : Down H) (F : List I) (xs : List (Mask I))
    (inside : ∀ x ∈ xs, both D H x) (unique : xs.Nodup)
    (zeroRows : Killed (both D H) xs F) : xs = [] := by
  by_cases empty : xs = []
  · exact empty
  obtain ⟨c,hc,top⟩ := maximal xs empty
  have row := (twists (intersection d h) xs F).mp zeroRows c (inside c hc)
  rw [pivot unique hc top] at row
  contradiction

end Fibre

namespace Fibre

/- The x exponents at a fixed sum. For the last branch, precomposition
   with z ↦ A-1-z complements all log₂ M low bits. -/
def width (M N s : Nat) := min M (min (s+1) (M+N-1-s))

theorem intervals (M N A B s a : Nat) (small : 0 < M) (order : M ≤ N)
    (shape : (A = M ∧ B = N) ∨ (A = N ∧ B = M)) (bound : s < M + N - 1) :
    (a < A ∧ a ≤ s ∧ s - a < B) ↔
      if s < M then a < width M N s
      else if s < N then s+1-B ≤ a ∧ a < s+1-B+M
      else a < A ∧ A-1-a < width M N s := by
  unfold width
  split
  · omega
  · split <;> omega

theorem middle (M N s : Nat) (lo : M ≤ s) (hi : s < N) : width M N s = M := by
  unfold width
  omega

theorem kept (M N s c : Nat) (h : c < M) (le : M ≤ N) :
    c < width M N s ↔ c ≤ s ∧ s < M+N-1-c := by
  unfold width
  omega

/-- The interval of sums for one retained mask has precisely this length. -/
theorem multiplicity (M N c : Nat) (h : c < M) (le : M ≤ N) :
    M+N-1-c-c = M+N-1-2*c ∧ c < M+N-1-c := by omega

/- One-variable monomial action of the digit recursion. c encodes the
   derivative choices, one bit per digit. Only the low b bits are read. -/
def action : Nat → Nat → Nat → Option Nat
  | 0, a, _ => some a
  | b+1, a, c =>
    match action b (a/2) (c/2) with
    | none => none
    | some r => if c%2 ≤ a%2 then some (2*r + (a%2 - c%2)) else none

def contained : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | b+1, c, a => c%2 ≤ a%2 ∧ contained b (c/2) (a/2)

theorem evaluate (b a c r : Nat) (bound : c < 2^b) :
    action b a c = some r ↔ contained b c a ∧ r+c = a := by
  induction b generalizing a c r with
  | zero =>
    have : c = 0 := by simp at bound; omega
    simp [action,contained,this,eq_comm]
  | succ b ih =>
    rw [Nat.pow_succ] at bound
    have smaller : c/2 < 2^b := by omega
    rw [action,contained]
    match eq : action b (a/2) (c/2) with
    | none =>
      simp only [reduceCtorEq,false_iff]
      rintro ⟨⟨_,h⟩,e⟩
      have contrary := (ih (a/2) (c/2) (r/2) smaller).mpr ⟨h,by omega⟩
      rw [eq] at contrary
      contradiction
    | some k =>
      have ⟨h,d⟩ := (ih _ _ _ smaller).mp eq
      by_cases lt : c%2 ≤ a%2
      · simp only [ite_true,Option.some.injEq,lt,h,true_and]
        omega
      · simp only [ite_false,reduceCtorEq,lt,false_and]

theorem idle (b a : Nat) : action b a 0 = some a := by
  rw [evaluate b a 0 a (Nat.pow_pos (by decide))]
  refine ⟨?_,rfl⟩
  induction b generalizing a with
  | zero => trivial
  | succ b ih => exact ⟨Nat.zero_le _,ih (a/2)⟩

/-- The extra high derivative digits of the larger Lean box are zero. -/
theorem extend (b k a c : Nat) (h : c < 2^b) :
    action (b+k) a c = action b a c := by
  induction b generalizing a c with
  | zero =>
    have : c = 0 := by simp at h; omega
    simp [this,action,idle]
  | succ b ih =>
    rw [Nat.pow_succ] at h
    rw [Nat.succ_add,action,action,ih _ _ (by omega)]

end Fibre

namespace Masked
variable {X Y W : Type}

structure Decomposition (add : W → X → Y → W) (target : X → Y → Bool) where
  view : Y → W → Bool
  low : X → W → Bool
  right : ∀ x y w, (view y (add w x y) ^^ low x w) = target x y

variable {add : W → X → Y → W} {target : X → Y → Bool}
variable (d : Decomposition add target) (o : X) (z : Y)
variable (left : ∀ y w, add w o y = w) (right : ∀ x w, add w x z = w)
variable (row : ∀ y, target o y = false) (col : ∀ x, target x z = false)

include d left right row col
theorem translation (x : X) (y : Y) (w : W) :
    d.view z (add w x y) = (d.view z w ^^ target x y) := by
  have same : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
  have first (a t) : d.view a t = d.low o t := by
    have h := d.right o a t
    rw [left,row] at h
    exact same _ _ h
  have second : d.view z w = d.low x w := by
    have h := d.right x z w
    rw [right,col] at h
    exact same _ _ h
  have h := d.right x y w
  rw [first,← second] at h
  rw [first,← h]
  cases d.view z w <;> cases d.low o (add w x y) <;> rfl

def total (target : X → Y → Bool) (l : List (X × Y)) :=
  l.foldr (fun p a => target p.1 p.2 ^^ a) false

def walk (add : W → X → Y → W) (w : W) (l : List (X × Y)) :=
  l.foldl (fun t p => add t p.1 p.2) w

theorem telescope (l : List (X × Y)) (w : W) :
    d.view z (walk add w l) = (d.view z w ^^ total target l) := by
  induction l generalizing w with
  | nil => simp [walk,total]
  | cons p l ih =>
    change d.view z (walk add (add w p.1 p.2) l) =
      (d.view z w ^^ (target p.1 p.2 ^^ total target l))
    rw [ih,translation d o z left right row col,Bool.xor_assoc]

/-- Any dependence of the output columns is a dependence of the target. -/
theorem dependence (l : List (X × Y)) (w : W) (zero : walk add w l = w) :
    total target l = false := by
  have t := telescope d o z left right row col l w
  rw [zero] at t
  cases e : d.view z w <;> cases f : total target l <;> simp_all

end Masked

#print axioms Fibre.change
#print axioms Fibre.linear
#print axioms Fibre.twists
#print axioms Fibre.maximal
#print axioms Fibre.pivot
#print axioms Fibre.same_kernel
#print axioms Fibre.nonsingular
#print axioms Fibre.intervals
#print axioms Fibre.middle
#print axioms Fibre.kept
#print axioms Fibre.multiplicity
#print axioms Fibre.evaluate
#print axioms Fibre.extend
#print axioms Masked.translation
#print axioms Masked.telescope
#print axioms Masked.dependence
