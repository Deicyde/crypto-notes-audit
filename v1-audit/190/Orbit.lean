import Std

/- Standalone point semantics for the two new lines. The original closed
   network has points (none,n) on its main line M and (some l,n) elsewhere.
   R is its partial injection. All odd positions of M have no predecessor. -/
namespace Bridge
variable {κ : Type}

abbrev Old (κ : Type) := Option κ × Int
inductive Point (κ : Type) where
  | old : Old κ → Point κ
  | main : Int → Point κ
  | feed : Int → Point κ
open Point

def src : Old κ → Point κ
  | (none,n) => main n
  | (some l,n) => old (some l,n)

inductive Step (R : Old κ → Old κ → Prop) : Point κ → Point κ → Prop
  | lift {x y} : R x y → Step R (src x) (old y)
  | split (n) : Step R (old (none,n)) (main n)
  | even (k) : Step R (feed (2*k)) (feed k)
  | odd (k) : Step R (feed (2*k+1)) (old (none,2*k+1))

def PartialInjection {X : Type} (T : X → X → Prop) : Prop :=
  ∀ ⦃x y z w⦄, T x y → T z w → (x = z ↔ y = w)

variable {R : Old κ → Old κ → Prop}
@[simp] theorem src_eq (x y : Old κ) : src x = src y ↔ x = y := by
  rcases x with ⟨_|l,n⟩ <;> rcases y with ⟨_|l',m⟩ <;> simp [src]
@[simp] theorem src_feed (x : Old κ) (n : Int) : src x ≠ feed n := by
  rcases x with ⟨_|l,m⟩ <;> simp [src]
@[simp] theorem src_M (x : Old κ) (n : Int) : src x ≠ old (none,n) := by
  rcases x with ⟨_|l,m⟩ <;> simp [src]

theorem preserves (h : PartialInjection R)
    (free : ∀ x k, ¬ R x (none, 2*k+1)) : PartialInjection (Step R) := by
  intro x y z w p q
  cases p <;> cases q <;>
    simp [Ne.symm (src_feed _ _), Ne.symm (src_M _ _)]
  all_goals first | exact h (by assumption) (by assumption) | omega | grind

inductive Reach {X : Type} (T : X → X → Prop) (x : X) : X → Prop
  | refl : Reach T x x
  | next {y z} : Reach T x y → T y z → Reach T x z

def projects (R : Old κ → Old κ → Prop) : Point κ → Prop
  | old x => Reach R (none,1) x
  | main n => Reach R (none,1) (none,n)
  | feed _ => False

theorem projects_src (x : Old κ) :
    projects R (src x) ↔ Reach R (none,1) x := by
  rcases x with ⟨_|l,n⟩ <;> rfl

theorem descend {p : Point κ} (path : Reach (Step R) (main 1) p) :
    projects R p := by
  induction path with
  | refl => exact Reach.refl
  | next _ e ih =>
    cases e with
    | lift h => exact Reach.next ((projects_src _).mp ih) h
    | split => exact ih
    | even => exact False.elim ih
    | odd => exact False.elim ih

theorem ascend {x : Old κ} (path : Reach R (none,1) x) :
    Reach (Step R) (main 1) (src x) := by
  induction path with
  | refl => exact Reach.refl
  | @next y z _ e ih =>
    have toOld := Reach.next ih (Step.lift e)
    rcases z with ⟨_|l,n⟩
    · exact toOld.next (.split n)
    · exact toOld

theorem hits (n : Int) : Reach (Step R) (main 1) (main n) ↔ Reach R (none,1) (none,n) :=
  ⟨fun h => descend h, fun h => ascend h⟩

def past : Nat → Point κ
  | 0 => main 1
  | 1 => old (none,1)
  | n+2 => feed (2^n)

theorem backward (n : Nat) : Step R (past (n+1)) (past n) := by
  match n with
  | 0 => exact .split 1
  | 1 => exact .odd 0
  | n+2 =>
    have eq : (2:Int)^(n+1) = 2*2^n := by rw [Int.pow_succ, Int.mul_comm]
    simp only [past, eq]
    exact .even _

theorem no_extra (n : Nat) (z : Int) : (past (κ := κ) (n+1)) ≠ main z := by
  cases n <;> simp [past]

section Infinite
variable {X : Type} {T : X → X → Prop} {x y : X}

theorem first (p : Reach T x y) :
    x = y ∨ ∃ z, T x z ∧ Reach T z y := by
  induction p with
  | refl => exact .inl rfl
  | next _ e ih =>
    obtain rfl | ⟨z, edge, path⟩ := ih
    · exact .inr ⟨_,e,.refl⟩
    · exact .inr ⟨z,edge,path.next e⟩

def Unbounded (T : X → X → Prop) (x : X) (measure : X → Int) : Prop :=
  ∀ b, ∃ y, Reach T x y ∧ b < measure y

inductive Iter (T : X → X → Prop) : X → Nat → X → Prop
  | zero (x : X) : Iter T x 0 x
  | succ {x y z : X} {n : Nat} : T x y → Iter T y n z → Iter T x (n+1) z

theorem every_forward {m : X → Int} (inj : PartialInjection T)
    (unbounded : Unbounded T x m) (n : Nat) : ∃ y, Iter T x n y := by
  induction n generalizing x with
  | zero => exact ⟨_,.zero _⟩
  | succ n ih =>
    obtain ⟨y,path,large⟩ := unbounded (m x)
    obtain same | ⟨z,e,_⟩ := first path
    · subst y; omega
    have more : Unbounded T z m := by
      intro b
      obtain ⟨w,p,h⟩ := unbounded (max (m x) b)
      obtain same | ⟨u,f,r⟩ := first p
      · subst w; omega
      obtain rfl := (inj e f).mp rfl
      exact ⟨w,r,by omega⟩
    obtain ⟨w,steps⟩ := ih more
    exact ⟨w,.succ e steps⟩

end Infinite

theorem forward (inj : PartialInjection R) (free : ∀ x k, ¬R x (none, 2*k+1))
    (far : ∀ b : Int, ∃ n, Reach R (none,1) (none,n) ∧ b < n)
    (k : Nat) : ∃ p, Iter (Step R) (main 1) k p := by
  refine every_forward (m := fun p => match p with | main n => n | _ => 0) (preserves inj free) ?_ k
  intro b
  obtain ⟨n,h,big⟩ := far b
  exact ⟨main n,(hits n).mpr h,big⟩

/- The paper's wire equations, with arbitrary signed integer positions.
   Each port number is explicitly checked to be in range. -/
def connects (d r n e s m : Int) : Prop :=
  0 ≤ r ∧ r < d ∧ 0 ≤ s ∧ s < e ∧ n % d = r ∧ m % e = s ∧ n / d = m / e

theorem split_wire (n m : Int) : connects 1 0 n 1 0 m ↔ n = m := by
  unfold connects
  omega

theorem even_wire (n m : Int) : connects 2 0 n 1 0 m ↔ n = 2*m := by
  unfold connects
  omega

theorem odd_wire (n m : Int) :
    connects 2 1 n 2 1 m ↔ ∃ k, n = 2*k+1 ∧ m = 2*k+1 := by
  unfold connects
  constructor
  · intro h
    exact ⟨n/2, by omega, by omega⟩
  · rintro ⟨k,rfl,rfl⟩
    omega

theorem free_odd (k : Int) : (2*k+1)%2 ≠ 0 := by omega

/- The main proof uses the *old* network. A completed permutation either
   projects to a forward step or fixes the projection. Even its inverse
   preserves forward reachability, provided the base has no predecessor. -/
theorem original_invariant {X : Type} {T : X → X → Prop} {base x y : X}
    (inj : PartialInjection T) (begins : ∀ z, ¬T z base)
    (step : T x y ∨ y = x) : Reach T base x ↔ Reach T base y := by
  obtain e | rfl := step
  · refine ⟨fun h => h.next e, fun h => ?_⟩
    cases h with
    | refl => exact False.elim (begins _ e)
    | next past f => exact (inj f e |>.mpr rfl) ▸ past
  · exact Iff.rfl

/- Negative control. These are the two additional lines D and J in
   the modified network, separate from the two-line construction above. -/
theorem pass_powers (i : Nat) :
    ∃ r : Int, (r = 0 ∨ r = 1) ∧ connects 4 r (4^i) 4 r (4^i) := by
  cases i with
  | zero => exact ⟨1, .inr rfl, by unfold connects; decide⟩
  | succ n =>
    refine ⟨0,.inl rfl,?_⟩
    unfold connects
    rw [Int.pow_succ]
    omega

theorem extra : connects 1 0 2 1 0 2 ∧ connects 4 2 2 2 1 1 := by unfold connects; decide

#print axioms pass_powers
#print axioms extra
#print axioms split_wire
#print axioms even_wire
#print axioms odd_wire
#print axioms free_odd
#print axioms original_invariant
#print axioms preserves
#print axioms hits
#print axioms backward
#print axioms no_extra
#print axioms forward
end Bridge
