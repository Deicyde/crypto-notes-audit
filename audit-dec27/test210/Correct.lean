import Expansion

namespace Test210
open Lean.Grind

variable {G A : Type}

theorem zero_draw (X : List G) (g : G → Nat) (lt : mass X g < X.length) :
    ∃ x ∈ X, g x = 0 := by
  induction X with
  | nil => exact (Nat.lt_irrefl 0 lt).elim
  | cons x X ih =>
    by_cases eq : g x = 0
    · exact ⟨x,List.mem_cons_self,eq⟩
    change g x + mass X g < X.length + 1 at lt
    obtain ⟨y,mem,zero⟩ := ih (by omega)
    exact ⟨y,List.mem_cons_of_mem x mem,zero⟩

variable [IntModule G] [IntModule A] [DecidableEq A]

def cubic (f : G → A) : Prop := ∀ (hs : List G), hs.length = 4 → ∀ x, iter hs f x = 0
def dist (X : List G) (f g : G → A) := mass X (fun x => neBit (f x) (g x))

variable (X : List G) (f q : G → A)

def predicts : Prop := ∀ x, X.length * mass (words X 4) (fun t => risk f q t x)
  ≤ 4 * rejects X 4 f

theorem correct_cubic (uniform : Uniform X) (pred : predicts X f q)
    (lt : 64 * rejects X 4 f < X.length ^ 5) :
    cubic (fun y => f y - q y) := by
  intro hs h x
  have bound := visit_bound hs x (fun y => mass (words X hs.length) (fun t => risk f q t y))
      X.length (4 * rejects X 4 f) (by rw [h]; exact pred)
  rw [← loss_total X uniform] at bound
  have lt' : X.length * mass (words X hs.length) (fun vs => loss hs vs x (risk f q)) <
      X.length * (words X hs.length).length := by
    refine Nat.lt_of_le_of_lt bound ?_
    rw [word_length,h, Nat.mul_comm X.length]
    change 16 * (4 * rejects X 4 f) < X.length ^ 4 * X.length
    rw [← Nat.mul_assoc,← Nat.pow_succ]
    exact lt
  obtain ⟨vs,mem,ok⟩ := zero_draw _ _ (Nat.lt_of_mul_lt_mul_left lt')
  have good := sound hs vs x f q (word_mem X _ mem).symm ok
  rw [iter_sub,good,rev_four hs q x h]
  grind

theorem correct_distance (pred : predicts X f q) :
    (X.length ^ 5 - 4 * rejects X 4 f) * dist X f (fun y => f y - q y) ≤
      X.length * rejects X 4 f := by
  unfold dist
  rw [← scale]
  change _ ≤ X.length * mass X (errors X 4 f)
  rw [← scale]
  apply mono
  intro x
  by_cases eq : q x = 0
  · have e : f x - q x = f x := by grind
    simp [e,neBit]
  have e : f x ≠ f x - q x := by grind
  have sep : ∀ t, 1 ≤ risk f q t x + neBit (iter t f x) 0 := by
    intro t
    unfold risk neBit
    split <;> split <;> grind
  have b := Nat.mul_le_mul_left X.length (mono (words X 4) sep)
  rw [plus,const,word_length,Nat.mul_one,Nat.mul_add,Nat.mul_comm X.length (X.length^4),
    ← Nat.pow_succ] at b
  rw [show Nat.succ 4 = 5 from rfl] at b
  have p := pred x
  simp only [neBit,e,↓reduceIte,Nat.mul_one]
  unfold errors
  omega

/-- Count every ordered quadruple and every base point. The conclusion holds
for all prescribed cubes, including coincident vertices and zero directions. -/
theorem correction (uniform : Uniform X) (lt : 64 * rejects X 4 f < X.length ^ 5) :
    ∃ P : G → A, cubic P ∧
      (X.length ^ 5 - 4 * rejects X 4 f) * dist X f P ≤ X.length * rejects X 4 f := by
  have pos : 0 < X.length := by
    by_cases e : X.length = 0
    · simp [e] at lt
    · omega
  let q := fun x => Classical.choose (predict X 4 f uniform pos x)
  have pred : predicts X f q := fun x => Classical.choose_spec (predict X 4 f uniform pos x)
  exact ⟨fun y => f y - q y,correct_cubic X f q uniform pred lt,
    correct_distance X f q pred⟩

#print axioms zero_draw
#print axioms correct_cubic
#print axioms correct_distance
#print axioms correction
end Test210
