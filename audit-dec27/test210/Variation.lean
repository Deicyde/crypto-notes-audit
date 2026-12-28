import Counts
namespace Test210
open Lean.Grind

variable {G A : Type} [IntModule G] [IntModule A] [DecidableEq A]

def neBit (a b : A) : Nat := if a = b then 0 else 1

omit [IntModule A] in
theorem tri (a b c : A) : neBit a c ≤ neBit a b + neBit b c := by
  unfold neBit; split <;> split <;> split <;> grind

variable (X : List G) (k : Nat) (f : G → A)

def errors (x : G) := mass (words X k) fun s => neBit (iter s f x) 0
def rejects := mass X (errors X k f)
def disagreements (x : G) :=
  mass (words X k) fun s => mass (words X k) fun t => neBit (iter s f x) (iter t f x)

theorem more_rejects : rejects X (k+1) f = mass X (fun a => rejects X k (D a f)) := by
  unfold rejects errors
  simp only [sum_words,iter]
  exact exchange _ _ _

omit [IntModule G] in
theorem two_draws (g : List G → List G → Nat) :
    mass (words X (k+1)) (fun s => mass (words X (k+1)) (g s)) =
    mass X (fun a => mass X (fun b =>
      mass (words X k) (fun s => mass (words X k) (fun t => g (a::s) (b::t))))) := by
  simp only [sum_words]
  apply replace
  intro a
  exact exchange _ _ _

/-- Changing one coordinate of two random draws tests a derivative
at a uniform base point, even when the prediction point x is fixed. -/
theorem first (uniform : Uniform X) (x : G) :
    mass X (fun a => mass X (fun b => mass (words X k) (fun s =>
      neBit (iter (a::s) f x) (iter (b::s) f x)))) = rejects X (k+1) f := by
  rw [exchange]
  refine Eq.trans ?_ (uniform x (errors X (k+1) f))
  apply replace
  intro b
  unfold errors
  rw [sum_words]
  refine Eq.trans ?_ (uniform (-b) (fun a => mass (words X k) (fun s =>
      neBit (iter (a::s) f (b+x)) 0)))
  apply replace
  intro a
  apply replace
  intro s
  rw [show a + -b = a-b by grind, show b+x = x+b by grind, ← exchange_direction]
  unfold neBit
  split <;> split <;> grind

theorem step (uniform : Uniform X) (x : G) :
    disagreements X (k+1) f x ≤
      X.length * mass X (fun a => disagreements X k (D a f) x) +
        (words X k).length * rejects X (k+1) f := by
  unfold disagreements
  rw [two_draws]
  have h := mono X fun a => mono X fun b => mono (words X k) fun s =>
    mono (words X k) fun t => tri (iter (a::s) f x) (iter (a::t) f x) (iter (b::t) f x)
  simp only [plus, const, scale] at h
  rw [first X k f uniform] at h
  exact h

theorem spread (uniform : Uniform X) (x : G) :
    X.length * disagreements X k f x ≤ k * (words X k).length * rejects X k f := by
  induction k generalizing f with
  | zero => simp [disagreements,words,mass,neBit]
  | succ k ih =>
    have u := mono X fun a => ih (D a f)
    rw [scale,scale,← more_rejects] at u
    have v := Nat.mul_le_mul_left X.length
      (Nat.le_trans (step X k f uniform x) (Nat.add_le_add u (Nat.le_refl _)))
    refine Nat.le_trans v (Nat.le_of_eq ?_)
    rw [word_length,word_length,Nat.pow_succ]; grind

/-- Pick one derivative value q which accounts for all but at most
k times the global rejection fraction, at this given x. -/
theorem predict (uniform : Uniform X) (pos : 0 < X.length) (x : G) :
    ∃ q : A, X.length * mass (words X k) (fun t => neBit (iter t f x) q)
      ≤ k * rejects X k f := by
  have p : 0 < (words X k).length := by rw [word_length]; exact Nat.pow_pos pos
  have small := spread X k f uniform x
  unfold disagreements at small
  rw [exchange, ← scale, Nat.mul_comm k, Nat.mul_assoc] at small
  obtain ⟨s,_,h⟩ := witness _ _ _ p small
  exact ⟨iter s f x,h⟩

#print axioms tri
#print axioms more_rejects
#print axioms two_draws
#print axioms first
#print axioms step
#print axioms spread
#print axioms predict

end Test210
