import Variation

/-! Coupling all sixteen occurrences at once. No distinctness or linear
independence of the fixed or auxiliary directions is required. -/
namespace Test210
open Lean.Grind
variable {G A : Type} [IntModule G]

def visit : List G → G → (G → Nat) → Nat
  | [], x, w => w x
  | a::t, x, w => visit t x w + visit t (x+a) w

def loss : List G → List G → G → (List G → G → Nat) → Nat
  | [], [], x, r => r [] x
  | a::t, v::s, x, r =>
    loss t s x (fun ds y => r (v::ds) y) +
    loss t s (x+a) (fun ds y => r ((v-a)::ds) y)
  | _, _, _, _ => 0

theorem visit_mass (X : List G) (hs : List G) (x : G) (g : G → G → Nat) :
    mass X (fun v => visit hs x (g v)) = visit hs x (fun y => mass X (fun v => g v y)) := by
  induction hs generalizing x with
  | nil => rfl
  | cons a t ih => simp only [visit,plus,ih]

theorem visit_bound (hs : List G) (x : G) (g : G → Nat) (N b : Nat)
    (le : ∀ y, N * g y ≤ b) :
    N * visit hs x g ≤ 2^hs.length * b := by
  induction hs generalizing x with
  | nil => simpa [visit] using le x
  | cons a t ih =>
    rw [visit,List.length_cons,Nat.pow_succ,Nat.mul_add]
    have u := Nat.add_le_add (ih x) (ih (x+a))
    exact Nat.le_trans u (Nat.le_of_eq (by grind))

theorem loss_total (X : List G) (uniform : Uniform X) (hs : List G)
    (x : G) (r : List G → G → Nat) :
    mass (words X hs.length) (fun vs => loss hs vs x r) =
      visit hs x (fun y => mass (words X hs.length) (fun ds => r ds y)) := by
  induction hs generalizing x r with
  | nil => rfl
  | cons a t ih =>
    simp only [List.length_cons,sum_words,loss,plus,ih,visit,visit_mass]
    congr 1
    apply congrArg (visit t (x+a))
    funext y
    refine Eq.trans ?_ (uniform (-a) (fun v => mass (words X t.length)
      (fun ds => r (v::ds) y)))
    apply replace
    intro v
    rw [show v + -a = v-a by grind]

variable [IntModule A]

/-- With one difference the signs in this expansion are reversed. -/
def revIter : List G → (G → A) → G → A
  | [], q, x => q x
  | a::t, q, x => revIter t q x - revIter t q (x+a)

theorem rev_two (a b : G) (t : List G) (q : G → A)
    (ih : ∀ y, revIter t q y = iter t q y) (x : G) :
    revIter (a::b::t) q x = iter (a::b::t) q x := by
  simp only [revIter,ih,cons_iter]
  grind

theorem rev_four (hs : List G) (q : G → A) (x : G) (h : hs.length = 4) :
    revIter hs q x = iter hs q x := by
  match hs with
  | [a,b,c,d] =>
    exact rev_two a b [c,d] q (rev_two c d [] q (fun _ => rfl)) x
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at h

theorem iter_sub (hs : List G) (f q : G → A) (x : G) :
    iter hs (fun y => f y - q y) x = iter hs f x - iter hs q x := by
  induction hs generalizing x with
  | nil => rfl
  | cons a t ih => simp only [cons_iter,ih]; grind

variable [DecidableEq A]

def risk (f q : G → A) (ds : List G) (x : G) := neBit (iter ds f x) (q x)

theorem sound (hs vs : List G) (x : G) (f q : G → A) (hl : hs.length = vs.length)
    (ok : loss hs vs x (risk f q) = 0) :
    iter hs f x = revIter hs q x := by
  induction hs generalizing x vs f with
  | nil =>
    cases vs with
    | cons => simp at hl
    | nil =>
      change neBit (f x) (q x) = 0 at ok
      simpa [neBit,iter,revIter] using ok
  | cons a t ih =>
    cases vs with
    | nil => simp at hl
    | cons v s =>
      have hlen : t.length = s.length := by simpa using hl
      change loss t s x (risk (D v f) q) + loss t s (x+a) (risk (D (v-a) f) q) = 0 at ok
      have l : iter (v::t) f x = revIter t q x := ih s x (D v f) hlen (by omega)
      have r : iter ((v-a)::t) f (x+a) = revIter t q (x+a) :=
        ih s (x+a) (D (v-a) f) hlen (by omega)
      rw [revIter,← l,← r,cons_iter,cons_iter,cons_iter,show x+a+(v-a)=x+v by grind]
      grind

#print axioms visit_mass
#print axioms visit_bound
#print axioms loss_total
#print axioms rev_two
#print axioms rev_four
#print axioms iter_sub
#print axioms sound

end Test210
