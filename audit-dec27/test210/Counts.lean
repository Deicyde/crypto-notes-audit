import Std

/-! Finite sums with multiplicity, so neither draws nor cube vertices are
deduplicated. A list of all group elements satisfies Uniform by translation. -/
namespace Test210
open Lean.Grind

variable {G A I J : Type}

def mass (X : List I) (f : I → Nat) := (X.map f).sum

theorem plus (X : List I) (f g : I → Nat) :
    mass X (fun i => f i + g i) = mass X f + mass X g := by
  induction X with
  | nil => rfl
  | cons a X ih => simp only [mass,List.map_cons,List.sum_cons] at *; omega

theorem scale (X : List I) (a : Nat) (f : I → Nat) :
    mass X (fun i => a * f i) = a * mass X f := by
  induction X with
  | nil => simp [mass]
  | cons i X ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.mul_add]

theorem const (X : List I) (a : Nat) : mass X (fun _ => a) = X.length * a := by
  induction X with
  | nil => exact (Nat.zero_mul _).symm
  | cons i X ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at *
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem exchange (X : List I) (Y : List J) (f : I → J → Nat) :
    mass X (fun i => mass Y (f i)) = mass Y (fun j => mass X (fun i => f i j)) := by
  induction X with
  | nil => exact ((const Y 0).trans (Nat.mul_zero _)).symm
  | cons i X ih =>
    change mass Y (f i) + mass X _ = mass Y (fun j => f i j + mass X (fun a => f a j))
    rw [ih,plus]

theorem mono (X : List I) {f g : I → Nat} (le : ∀ i, f i ≤ g i) :
    mass X f ≤ mass X g := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons i X ih => exact Nat.add_le_add (le i) ih

theorem replace (X : List I) {f g : I → Nat} (eq : ∀ i, f i = g i) :
    mass X f = mass X g := congrArg (mass X) (funext eq)

theorem witness (X : List I) (f : I → Nat) (b : Nat)
    (pos : 0 < X.length) (small : mass X f ≤ X.length * b) :
    ∃ i ∈ X, f i ≤ b := by
  induction X with
  | nil => exact (Nat.lt_irrefl 0 pos).elim
  | cons i X ih =>
    by_cases h : f i ≤ b
    · exact ⟨i, List.mem_cons_self,h⟩
    change f i + mass X f ≤ (X.length + 1) * b at small
    rw [Nat.succ_mul] at small
    have p : 0 < X.length := by
      by_cases e : X.length = 0
      · rw [e,Nat.zero_mul] at small; omega
      · omega
    obtain ⟨j,hj,le⟩ := ih p (by omega)
    exact ⟨j,List.mem_cons_of_mem i hj,le⟩

def words (X : List G) : Nat → List (List G)
  | 0 => [[]]
  | k+1 => X.flatMap fun a => (words X k).map (a :: ·)

theorem sum_words (X : List G) (k : Nat) (f : List G → Nat) :
    mass (words X (k+1)) f = mass X (fun a => mass (words X k) (fun t => f (a::t))) := by
  rw [words]
  generalize words X k = W
  induction X with
  | nil => rfl
  | cons a X ih =>
    simp only [mass,List.flatMap_cons,List.map_append,List.map_cons,List.sum_cons,
      List.sum_append_nat,List.map_map,Function.comp_def] at *
    rw [ih]

theorem word_length (X : List G) (k : Nat) : (words X k).length = X.length^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := sum_words X k (fun _ => 1)
    rw [const,const,const,ih] at h
    simpa [Nat.pow_succ,Nat.mul_comm] using h

theorem word_mem (X : List G) (k : Nat) {w : List G} (e : w ∈ words X k) : w.length = k := by
  induction k generalizing w with
  | zero => simp [words] at e; simp [e]
  | succ k ih =>
    rw [words] at e
    obtain ⟨_,_,hw⟩ := List.mem_flatMap.mp e
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    rw [List.length_cons,ih ht]

variable [IntModule G] [IntModule A]

def Uniform (X : List G) : Prop := ∀ (h : G) (f : G → Nat),
  mass X (fun y => f (y+h)) = mass X f

def D (a : G) (f : G → A) (x : G) := f (x+a) - f x

def iter : List G → (G → A) → G → A
  | [], f => f
  | a::t, f => iter t (D a f)

theorem cons_iter (a : G) (t : List G) (f : G → A) (x : G) :
    iter (a::t) f x = iter t f (x+a) - iter t f x := by
  induction t generalizing f with
  | nil => rfl
  | cons b t ih =>
    have commute : D b (D a f) = D a (D b f) := by
      funext y
      unfold D
      have e : y+b+a=y+a+b := by grind
      rw [e]
      grind
    change iter t (D b (D a f)) x = _
    rw [commute]
    exact ih (D b f)

theorem exchange_direction (x a b : G) (t : List G) (f : G → A) :
    iter (a::t) f x - iter (b::t) f x = iter ((a-b)::t) f (x+b) := by
  rw [cons_iter,cons_iter,cons_iter,show x+b+(a-b) = x+a by grind]
  grind

#print axioms plus
#print axioms scale
#print axioms const
#print axioms exchange
#print axioms mono
#print axioms replace
#print axioms witness
#print axioms sum_words
#print axioms word_length
#print axioms word_mem
#print axioms cons_iter
#print axioms exchange_direction
end Test210
