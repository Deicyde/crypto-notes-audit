import Std

namespace Audit220

abbrev Mask (A : Type) := A → Bool
variable {A : Type}

def bot : Mask A := fun _ => false
def top : Mask A := fun _ => true
def meet (x y : Mask A) : Mask A := fun i => x i && y i
def join (x y : Mask A) : Mask A := fun i => x i || y i
def bar (x : Mask A) : Mask A := fun i => !(x i)
def diff (x y : Mask A) : Mask A := meet x (bar y)
def rest (x : Mask (Option A)) : Mask A := fun i => x (some i)

def Submod (h : Mask A → Int) : Prop :=
  ∀ x y, h (join x y) + h (meet x y) ≤ h x + h y

/-- Equivalent to disjoint weak monotonicity, with shared part x ∩ y. -/
def Weak (h : Mask A → Int) : Prop :=
  ∀ x y, h (diff x y) + h (diff y x) ≤ h x + h y

structure Basic (h : Mask A → Int) : Prop where
  empty : h bot = 0
  sub : Submod h
  weak : Weak h

def Pure (h : Mask A → Int) : Prop := ∀ x, h (bar x) = h x

theorem involution (x : Mask A) : bar (bar x) = x := by
  funext i
  simp [bar]

theorem demorgan1 (x y : Mask A) : bar (join x y) = meet (bar x) (bar y) := by
  funext i
  simp [join,meet,bar]

theorem demorgan2 (x y : Mask A) : bar (meet x y) = join (bar x) (bar y) := by
  funext i
  simp [join,meet,bar]

theorem symmetric_weak (h : Mask A → Int) (s : Submod h) (p : Pure h) : Weak h := by
  intro x y
  have u := s (bar x) y
  have c : bar (join (bar x) y) = diff x y := by rw [demorgan1,involution]; rfl
  have d : meet (bar x) y = diff y x := by
    funext i
    simp [diff,meet,Bool.and_comm]
  rw [← p (join (bar x) y),c,d,p x] at u
  exact u

def symm (h : Mask A → Int) (x : Mask A) : Int := h x + h (bar x) - h top

theorem symmetric_table (h : Mask A → Int) (e : h bot = 0) (s : Submod h) :
    Basic (symm h) ∧ Pure (symm h) := by
  have p : Pure (symm h) := by
    intro x
    unfold symm
    rw [involution, Int.add_comm (h (bar x))]
  have u : Submod (symm h) := by
    intro x y
    unfold symm
    rw [demorgan1,demorgan2]
    have v := s x y
    have w := s (bar x) (bar y)
    omega
  have z : symm h bot = 0 := by
    change h bot + h top - h top = 0
    omega
  exact ⟨⟨z,u,symmetric_weak _ u p⟩,p⟩

/-- The new party is none. It purifies the old parties as a single group. -/
def lift (h : Mask A → Int) (x : Mask (Option A)) : Int :=
  if x none then h (bar (rest x)) else h (rest x)

theorem lift_pure (h : Mask A → Int) : Pure (lift h) := by
  intro x
  have r : rest (bar x) = bar (rest x) := rfl
  unfold lift
  rw [r,involution]
  cases e : x none <;> simp [bar,e]

theorem cross (h : Mask A → Int) (w : Weak h) (x y : Mask A) :
    h (bar (join x y)) + h (meet x y) ≤ h (bar x) + h y := by
  have u := w (bar x) y
  have e : diff y (bar x) = meet x y := by
    unfold diff
    rw [involution]
    funext i
    simp [meet,Bool.and_comm]
  rw [e] at u
  rw [demorgan1]
  exact u

theorem lift_sub (h : Mask A → Int) (b : Basic h) : Submod (lift h) := by
  intro x y
  have rj : rest (join x y) = join (rest x) (rest y) := rfl
  have rm : rest (meet x y) = meet (rest x) (rest y) := rfl
  have ej : join x y none = (x none || y none) := rfl
  have em : meet x y none = (x none && y none) := rfl
  unfold lift
  rw [rj,rm,ej,em]
  cases ex : x none <;> cases ey : y none
  · exact b.sub _ _
  · have t := cross _ b.weak (rest y) (rest x)
    have cj : join (rest y) (rest x) = join (rest x) (rest y) := by
      funext i; simp [join,Bool.or_comm]
    have cm : meet (rest y) (rest x) = meet (rest x) (rest y) := by
      funext i; simp [meet,Bool.and_comm]
    rw [cj,cm,Int.add_comm (h (bar (rest y)))] at t
    exact t
  · exact cross _ b.weak _ _
  · have t := b.sub (bar (rest x)) (bar (rest y))
    rw [← demorgan1,← demorgan2,Int.add_comm] at t
    exact t

theorem lift_basic (h : Mask A → Int) (b : Basic h) : Basic (lift h) :=
  ⟨b.empty,lift_sub _ b,symmetric_weak _ (lift_sub _ b) (lift_pure _)⟩

theorem pure_on_zero_total (h : Mask A → Int) (b : Basic h) (z : h top = 0) : Pure h := by
  intro x
  have both (y : Mask A) : h (bar y) ≤ h y := by
    have v := b.weak top y
    have d : diff top y = bar y := by funext i; simp [diff,meet,top]
    have e : diff y top = bot := by funext i; simp [diff,meet,top,bar,bot]
    rw [d,e,b.empty,z] at v
    omega
  have f := both (bar x)
  rw [involution] at f
  have g := both x
  omega

#print axioms involution
#print axioms demorgan1
#print axioms demorgan2
#print axioms symmetric_weak
#print axioms symmetric_table
#print axioms lift_pure
#print axioms cross
#print axioms lift_sub
#print axioms lift_basic
#print axioms pure_on_zero_total

end Audit220
