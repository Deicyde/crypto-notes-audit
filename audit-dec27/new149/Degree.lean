import Std

/- Integer linear combinations of products of allowed bits. An atom
   multiplies by a 0/1 value, coded as a conditional. -/
namespace Audit149

variable {Ω : Type} {A : (Ω → Bool) → Prop} {v w : Nat} {f g : Ω → Int}

def bit (a : Ω → Bool) (x : Ω) : Int := if a x then 1 else 0

def signTimes (b : Ω → Bool) (f : Ω → Int) (x : Ω) : Int :=
  if b x then -(f x) else f x

inductive Degree (A : (Ω → Bool) → Prop) : Nat → (Ω → Int) → Prop where
  | const (w : Nat) (c : Int) : Degree A w (fun _ => c)
  | add {w : Nat} {f g : Ω → Int} (p : Degree A w f) (q : Degree A w g) :
      Degree A w (fun z => f z + g z)
  | sub {w : Nat} {f g : Ω → Int} (p : Degree A w f) (q : Degree A w g) :
      Degree A w (fun z => f z - g z)
  | atom {w v : Nat} {f : Ω → Int} {a : Ω → Bool} (ha : A a) (lt : v < w)
      (p : Degree A v f) : Degree A w (fun z => if a z then f z else 0)

def Closed (A : (Ω → Bool) → Prop) : Prop :=
  ∀ b a, A b → A a → A (fun z => b z ^^ a z)

theorem sign_degree (closed : Closed A) (pos : 0 < w)
    {b : Ω → Bool} (hb : A b) (p : Degree A w f) : Degree A w (signTimes b f) := by
  induction p with
  | const w c =>
    have eq : signTimes b (fun _ => c) = fun z => c - (if b z then 2*c else 0) := by
      funext z
      simp only [signTimes]
      split <;> omega
    rw [eq]
    exact .sub (.const w c) (.atom hb pos (.const 0 (2*c)))
  | @add w f g _ _ ih jh =>
    have eq : signTimes b (fun z => f z + g z) =
        fun z => signTimes b f z + signTimes b g z := by
      funext z
      simp only [signTimes]
      split <;> omega
    rw [eq]
    exact .add (ih pos) (jh pos)
  | @sub w f g _ _ ih jh =>
    have eq : signTimes b (fun z => f z - g z) =
        fun z => signTimes b f z - signTimes b g z := by
      funext z
      simp only [signTimes]
      split <;> omega
    rw [eq]
    exact .sub (ih pos) (jh pos)
  | @atom w v f a ha lt pf _ =>
    have eq : signTimes b (fun z => if a z then f z else 0) =
        fun z => (if b z ^^ a z then f z else 0) - (if b z then f z else 0) := by
      funext z
      simp only [signTimes]
      cases b z <;> cases a z <;> simp
    rw [eq]
    exact .sub (.atom (closed _ _ hb ha) lt pf) (.atom hb lt pf)

def correct (b : Ω → Bool) (f : Ω → Int) (z : Ω) := bit b z + signTimes b f z

theorem corrected_degree (closed : Closed A) (pos : 0 < w)
    {b : Ω → Bool} (hb : A b) (p : Degree A w f) : Degree A w (correct b f) :=
  .add (.atom hb pos (.const 0 1)) (sign_degree closed pos hb p)

theorem corrected_agreement (a b : Ω → Bool) (f : Ω → Int) (z : Ω) :
    correct b f z = bit (fun x => a x ^^ b x) z ↔ f z = bit a z := by
  cases ha : a z <;> cases hb : b z <;> simp [correct,bit,signTimes,ha,hb] <;> omega

theorem pullback {Ω' : Type} {B : (Ω' → Bool) → Prop} (T : Ω' → Ω)
    (preserves : ∀ a, A a → B (fun z => a (T z))) (p : Degree A w f) :
    Degree B w (fun z => f (T z)) := by
  induction p with
  | const => exact .const _ _
  | add _ _ ih jh => exact .add ih jh
  | sub _ _ ih jh => exact .sub ih jh
  | atom ha lt _ ih => exact .atom (preserves _ ha) lt ih

def joint (l : List (Ω → Bool)) (z : Ω) : Bool := l.all (fun a => a z)

theorem plain (l : List (Ω → Bool)) (allowed : ∀ a ∈ l, A a) :
    Degree A l.length (bit (joint l)) := by
  induction l with
  | nil => exact .const 0 1
  | cons a l ih =>
    have pe := ih (fun x hx => allowed x (List.mem_cons_of_mem _ hx))
    have eq : bit (joint (a::l)) = fun z => if a z then bit (joint l) z else 0 := by
      funext z
      cases h : a z <;> simp [joint,bit,h]
    rw [eq]
    exact .atom (allowed a List.mem_cons_self) (Nat.lt_succ_self _) pe

/-- A length-k conjunction scaled by 2^(k-w) can be represented in degree w.
    When k ≤ w the exponent is zero. -/
theorem packed (closed : Closed A) (pos : 0 < w) (l : List (Ω → Bool))
    (allowed : ∀ a ∈ l, A a) :
    Degree A w (fun z => if joint l z then (2 : Int)^(l.length-w) else 0) := by
  induction l with
  | nil => simpa [joint] using (Degree.const (A := A) w 1)
  | cons a l ih =>
    have ha := allowed a List.mem_cons_self
    have rest : ∀ x ∈ l, A x := fun x hx => allowed x (List.mem_cons_of_mem _ hx)
    by_cases fits : l.length < w
    · have eq : (fun z => if joint (a::l) z then (2 : Int)^((a::l).length-w) else 0) =
          fun z => if a z then bit (joint l) z else 0 := by
        have zero : (a::l).length-w = 0 := by simp only [List.length_cons]; omega
        funext z
        rw [zero]
        cases h : a z <;> simp [joint,bit,h]
      rw [eq]
      exact .atom ha fits (plain l rest)
    · let F := fun z => if joint l z then (2 : Int)^(l.length-w) else 0
      have p : Degree A w F := ih rest
      have eq : (fun z => if joint (a::l) z then (2 : Int)^((a::l).length-w) else 0) =
          fun z => F z - signTimes a F z := by
        have shift : (a::l).length-w = l.length-w+1 := by simp only [List.length_cons]; omega
        funext z
        rw [shift, Int.pow_succ]
        have prod : joint (a::l) z = (a z && joint l z) := by simp [joint]
        rw [prod]
        unfold signTimes F
        cases a z <;> cases joint l z <;> simp <;> omega
      rw [eq]
      exact .sub p (sign_degree closed pos ha p)

#print axioms sign_degree
#print axioms corrected_degree
#print axioms corrected_agreement
#print axioms pullback
#print axioms plain
#print axioms packed
end Audit149

namespace Audit149
variable {Ω : Type} {A : (Ω → Bool) → Prop} {f : Ω → Int} {v w : Nat}

theorem Degree.raise (p : Degree A v f) (le : v ≤ w) : Degree A w f := by
  induction p with
  | const => exact .const _ _
  | add _ _ ih jh => exact .add (ih le) (jh le)
  | sub _ _ ih jh => exact .sub (ih le) (jh le)
  | atom ha lt p _ => exact .atom ha (by omega) p

#print axioms Degree.raise
end Audit149
