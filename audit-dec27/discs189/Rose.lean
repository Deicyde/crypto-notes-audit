import Std

/- Adapted from the CC0 definitions Word and Triangulation.wordPath in
   note 189, pin and paths in the accompanying README. -/
namespace Discs189.Rose

abbrev Word (k : Nat) := List (Fin k × Bool)

variable {k : Nat}

def wordPath (w : Word k) : List Nat :=
  w.flatMap fun l => bif l.2 then [0, 2 * l.1.val + 1, 2 * l.1.val + 2] else [0, 2 * l.1.val + 2, 2 * l.1.val + 1]

theorem starts (w : Word k) : (wordPath w).headD 0 = 0 := by
  obtain _ | ⟨⟨_, _ | _⟩, _⟩ := w <;> rfl

theorem length (w : Word k) : (wordPath w).length = 3*w.length := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rcases l with ⟨i,b⟩
    let pre := bif b then [0, 2*i.val+1, 2*i.val+2] else [0, 2*i.val+2, 2*i.val+1]
    have raw : wordPath ((i,b)::w) = pre ++ wordPath w := rfl
    have three : pre.length = 3 := by cases b <;> rfl
    rw [raw, List.length_append, three, ih, List.length_cons]
    omega

def first : Word 2 :=
  List.replicate 2 (0, false) ++ List.replicate 182 (1, true) ++
    List.replicate 2 (0, true) ++ List.replicate 183 (1, false)

theorem fixed : wordPath ([(1, true)] : Word 2) = [0,3,4] ∧
    first.length = 369 ∧ 3 * (wordPath first).length = 3321 := by
  rw [length]
  have h : first.length = 369 := by simp only [first, List.length_append, List.length_replicate]
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

/-- Pair the integral edge chain with any antisymmetric edge function.
The source stores the final return to vertex zero implicitly. -/
def integral (f : Nat → Nat → Int) : List Nat → Int
  | [] => 0
  | x :: xs => f x (xs.headD 0) + integral f xs

def evaluate (f : Nat → Nat → Int) (w : Word k) := integral f (wordPath w)

def forward (f : Nat → Nat → Int) (i : Fin k) : Int :=
  f 0 (2*i.val+1) + f (2*i.val+1) (2*i.val+2) + f (2*i.val+2) 0

variable {f : Nat → Nat → Int}

theorem letter (anti : ∀ i j, f j i = - f i j) (i : Fin k) (b : Bool) (w : Word k) :
    evaluate f ((i,b)::w) = (if b then forward f i else -forward f i) + evaluate f w := by
  unfold evaluate
  have raw : wordPath ((i,b)::w) =
      (bif b then [0, 2*i.val+1, 2*i.val+2] else [0, 2*i.val+2, 2*i.val+1]) ++ wordPath w := rfl
  rw [raw]
  have last : (wordPath w).head?.getD 0 = 0 := by simpa using starts w
  cases b <;> simp [integral, last, forward]
  all_goals
    have h₁ := anti 0 (2*i.val+1)
    have h₂ := anti (2*i.val+1) (2*i.val+2)
    have h₃ := anti (2*i.val+2) 0
    omega

theorem concat (anti : ∀ i j, f j i = - f i j) (u v : Word k) :
    evaluate f (u++v) = evaluate f u + evaluate f v := by
  induction u with
  | nil => exact (Int.zero_add _).symm
  | cons l u ih =>
    rcases l with ⟨i,b⟩
    rw [List.cons_append, letter anti, letter anti i b u, ih, Int.add_assoc]

def invert (u : Word k) : Word k := u.reverse.map (fun l => (l.1, !l.2))
def comm (u v : Word k) := invert u ++ invert v ++ u ++ v

theorem backwards (anti : ∀ i j, f j i = - f i j) (u : Word k) :
    evaluate f (invert u) = - evaluate f u := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    rcases l with ⟨i,b⟩
    have inv : invert ((i,b)::u) = invert u ++ [(i,!b)] := by simp [invert]
    rw [inv, concat anti, ih, letter anti, letter anti]
    have zero : evaluate f ([] : Word k) = 0 := rfl
    cases b <;> simp [zero] <;> omega

theorem twice_comm (anti : ∀ i j, f j i = - f i j) (u v : Word k) :
    evaluate f (comm u v ++ comm u v) = 0 := by
  simp only [comm, concat anti, backwards anti]
  omega

#print axioms starts
#print axioms length
#print axioms fixed
#print axioms letter
#print axioms concat
#print axioms backwards
#print axioms twice_comm

end Discs189.Rose
