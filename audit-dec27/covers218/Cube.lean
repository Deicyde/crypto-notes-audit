import Std

namespace Private
abbrev Pt := List Bool

variable {A : Type} [Zero A] [Sub A] [Add A] [Mul A] [One A]

/-- Algebraic identities used in the argument. Real addition, subtraction and
    multiplication have each of these properties. -/
structure Laws (A : Type) [Zero A] [Sub A] [Add A] [Mul A] [One A] : Prop where
  diff : ∀ a b : A, a-b = 0 ↔ a=b
  diff_sum : ∀ a b c d : A, (a+b)-(c+d) = (a-c)+(b-d)
  diff_prod : ∀ a b c d : A, (a*b)-(c*d) = (a-c)*b + c*(b-d)
  step : ∀ a b : A, (a+b)-a = b
  add_zero : ∀ a : A, a+0=a
  annihilate : ∀ a b : A, a*b = 0 ↔ a=0 ∨ b=0
  unit : (1 : A) ≠ 0

def side (f : Pt → A) (b : Bool) (x : Pt) := f (b::x)
def delta (f : Pt → A) (x : Pt) := side f true x - side f false x

def weight [DecidableEq A] : Nat → (Pt → A) → Nat
  | 0, f => if f [] = 0 then 0 else 1
  | n+1, f => weight n (side f false) + weight n (side f true)

/-- Degree strictly below d, with level zero reserved for the zero function.
    Only arguments with the specified number of bits matter. -/
def below : Nat → Nat → (Pt → A) → Prop
  | 0, d, f => d = 0 → f [] = 0
  | n+1, d, f => below n d (side f false) ∧ below n d (side f true) ∧
      below n (d-1) (delta f)

omit [Add A] [Mul A] [One A] in
theorem at_zero (n : Nat) (f : Pt → A) (h : below n 0 f) :
    ∀ x, x.length = n → f x = 0 := by
  induction n generalizing f with
  | zero => intro x hx; have : x = [] := by simpa using hx
            subst x; exact h rfl
  | succ n ih =>
    rintro (_|⟨b,xs⟩) hx
    · simp at hx
    simp only [List.length_cons,Nat.succ.injEq] at hx
    rw [below] at h
    cases b
    · exact ih _ h.1 xs hx
    · exact ih _ h.2.1 xs hx

variable (laws : Laws A)
include laws

theorem of_zero (n d : Nat) (f : Pt → A) (h : ∀ x, x.length=n → f x=0) :
    below n d f := by
  induction n generalizing d f with
  | zero => exact fun _ => h [] rfl
  | succ n ih =>
    rw [below]
    have s (b : Bool) (x) (hx : List.length x=n) : side f b x=0 := h (b::x) (by simp [hx])
    exact ⟨ih d _ (s false), ih d _ (s true), ih _ _ fun x hx =>
      (laws.diff _ _).mpr ((s true x hx).trans (s false x hx).symm)⟩

theorem lower_add (n d : Nat) (f g : Pt → A) (hf : below n d f) (hg : below n d g) :
    below n d (fun x => f x + g x) := by
  induction n generalizing d f g with
  | zero =>
    rw [below] at *
    intro h
    rw [hf h,hg h]
    have t := laws.step 0 0
    exact (laws.diff _ _).mp t
  | succ n ih =>
    rw [below] at *
    refine ⟨ih _ _ _ hf.1 hg.1, ih _ _ _ hf.2.1 hg.2.1, ?_⟩
    have e : delta (fun x => f x + g x) = fun x => delta f x + delta g x := by
      funext x
      exact laws.diff_sum _ _ _ _
    rw [e]
    exact ih _ _ _ hf.2.2 hg.2.2

theorem lower_mul (n d e : Nat) (f g : Pt → A) (hf : below n d f) (hg : below n e g) :
    below n (d+e-1) (fun x => f x * g x) := by
  induction n generalizing d e f g with
  | zero =>
    rw [below] at *
    intro h
    apply (laws.annihilate _ _).mpr
    by_cases a : d=0
    · exact Or.inl (hf a)
    · exact Or.inr (hg (by omega))
  | succ n ih =>
    by_cases z : d=0
    · subst d
      exact of_zero laws _ _ _ fun x hx => (laws.annihilate _ _).mpr (.inl (at_zero _ _ hf x hx))
    rw [below] at *
    refine ⟨ih _ _ _ _ hf.1 hg.1, ih _ _ _ _ hf.2.1 hg.2.1, ?_⟩
    have split : delta (fun x => f x * g x) =
        fun x => delta f x * side g true x + side f false x * delta g x := by
      funext x
      exact laws.diff_prod _ _ _ _
    rw [split]
    apply lower_add laws
    · rw [show d+e-1-1 = d-1+e-1 by omega]
      exact ih _ _ _ _ hf.2.2 hg.2.1
    · by_cases ze : e=0
      · have h : e-1=0 := by omega
        have hx := hg.2.2
        rw [h] at hx
        exact of_zero laws _ _ _ fun x xlen => (laws.annihilate _ _).mpr (.inr (at_zero _ _ hx x xlen))
      · rw [show d+e-1-1 = d+(e-1)-1 by omega]
        exact ih _ _ _ _ hf.1 hg.2.2

theorem constant (n : Nat) (c : A) : below n 1 (fun _ => c) := by
  induction n with
  | zero => exact fun h => by contradiction
  | succ n ih =>
    rw [below]
    exact ⟨ih,ih,of_zero laws _ _ _ fun _ _ => (laws.diff _ _).mpr rfl⟩

def residual : List A → A → Pt → A
  | a::as, c, b::bs => residual as c bs + (if b then a else 0)
  | _, c, _ => c

theorem affine (as : List A) (c : A) : below as.length 2 (residual as c) := by
  induction as generalizing c with
  | nil => exact fun h => by contradiction
  | cons a as ih =>
    rw [List.length_cons,below]
    have same (b : Bool) : side (residual (a::as) c) b =
        fun x => residual as c x + (if b then a else 0) := by
      funext x; rfl
    have const_two (b : A) (n : Nat) : below n 2 (fun _ => b) := by
      induction n with
      | zero => exact fun h => by contradiction
      | succ n ip =>
        rw [below]
        exact ⟨ip,ip,of_zero laws _ _ _ fun _ _ => (laws.diff _ _).mpr rfl⟩
    have diff : delta (residual (a::as) c) = fun _ => a := by
      funext x
      unfold delta
      rw [same, same]
      simp only [Bool.false_eq_true,ite_false,ite_true, laws.add_zero, laws.step]
    rw [same, same, diff]
    exact ⟨lower_add laws _ _ _ _ (ih c) (const_two _ _),
      lower_add laws _ _ _ _ (ih c) (const_two _ _), constant laws _ _⟩

def prod : List (Pt → A) → Pt → A
  | [], _ => 1
  | f::fs, x => f x * prod fs x

theorem prod_ne (fs : List (Pt → A)) (x : Pt) :
    prod fs x ≠ 0 ↔ ∀ f ∈ fs, f x ≠ 0 := by
  induction fs with
  | nil => simp [prod, laws.unit]
  | cons f fs ih =>
    rw [prod, ne_eq, laws.annihilate, not_or, List.forall_mem_cons]
    exact and_congr Iff.rfl ih

theorem prod_degree (n : Nat) (fs : List (Pt → A))
    (each : ∀ f ∈ fs, below n 2 f) : below n (fs.length + 1) (prod fs) := by
  induction fs with
  | nil => exact constant laws n 1
  | cons f fs ih =>
    have tail := ih (fun g hg => each g (List.mem_cons_of_mem _ hg))
    have d := lower_mul laws n _ _ _ _ (each f List.mem_cons_self) tail
    rwa [show 2+(fs.length+1)-1=(f::fs).length+1 by simp; omega] at d

#print axioms at_zero
#print axioms of_zero
#print axioms lower_add
#print axioms lower_mul
#print axioms constant
#print axioms affine
#print axioms prod_ne
#print axioms prod_degree
end Private
