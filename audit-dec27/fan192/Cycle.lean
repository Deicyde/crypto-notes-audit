import Mark

namespace Ring192

def left (X Y : Nat → Word) (n i : Nat) : Word :=
  X i ++ (mark (i%n) ++ Y (i+1))

def right (X Y : Nat → Word) (n i : Nat) : Word :=
  X (i+1) ++ (mark (i%n) ++ Y i)

theorem different {i n j : Nat} (p : 0 < j) (b : j < n) : i%n ≠ (i+j)%n := by
  have r := Nat.mod_lt i (by omega : 0 < n)
  rw [← Nat.mod_add_mod i n j]
  by_cases h : i%n + j < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : i%n+j ≥ n),
        Nat.mod_eq_of_lt (by omega : i%n+j-n < n)]
    omega

/- Follow the first marker leaving a shortest port once around the cycle. -/
theorem noRise {X Y : Nat → Word} {n : Nat} (pos : 0 < n)
    (period : ∀ i, X (i+n) = X i) (steps : ∀ i, left X Y n i = right X Y n i)
    (i : Nat) (low : ∀ j, (X i).length ≤ (X j).length) :
    (X (i+1)).length = (X i).length := by
  unfold left right at steps
  by_cases rise : (X i).length < (X (i+1)).length
  · have push : ∀ k, k < n → occurs (i%n) (X i).length (X (i+k+1)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have h := at_start (X i) (Y (i+1)) (i%n)
        rw [steps i] at h
        exact before h (low _) (fun he => False.elim ((Nat.ne_of_lt rise) he))
      | succ k ih =>
        intro b
        have h := (ih (by omega)).extend (mark ((i+k+1)%n) ++ Y (i+k+1+1))
        rw [steps (i+k+1)] at h
        exact before h (low _) (fun _ => different (i:=i) (j:=k+1) (by omega) b)
    have h := (push (n-1) (by omega)).len
    rw [show i+(n-1)+1 = i+n by omega,period] at h
    omega
  · have := low (i+1)
    omega

theorem hasMin (f : Nat → Nat) : ∃ i, ∀ j, f i ≤ f j := by
  suffices h : ∀ m i, f i = m → ∃ i, ∀ j, f i ≤ f j from h _ 0 rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i hi
    by_cases h : ∀ j, f i ≤ f j
    · exact ⟨i,h⟩
    · obtain ⟨j,hj⟩ := Classical.not_forall.mp h
      exact ih (f j) (by omega) j rfl

theorem all_equal {X Y : Nat → Word} {n : Nat} (pos : 0 < n)
    (period : ∀ i, X (i+n) = X i) (steps : ∀ i, left X Y n i = right X Y n i) :
    ∀ a b, (X a).length = (X b).length := by
  obtain ⟨i,low⟩ := hasMin (fun j => (X j).length)
  have forward : ∀ k, (X (i+k)).length = (X i).length := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (noRise pos period steps (i+k) (by rw [ih]; exact low)).trans ih
  have atMin (j : Nat) : (X j).length = (X i).length := by
    have p : ∀ q, X (j+q*n) = X j := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul,← Nat.add_assoc,period,ih]
    have big := Nat.le_mul_of_pos_right i pos
    have f := forward (j+i*n-i)
    rw [Nat.add_sub_of_le (by omega),p] at f
    exact f
  exact fun a b => (atMin a).trans (atMin b).symm

#print axioms different
#print axioms noRise
#print axioms hasMin
#print axioms all_equal

def join (f : Nat → Word) : Nat → Word
  | 0 => []
  | k+1 => join f k ++ f k

theorem split {f g : Nat → Word} (h : ∀ i, (f i).length = (g i).length) (n : Nat) :
    join f n = join g n ↔ ∀ i, i < n → f i = g i := by
  induction n with
  | zero => simp [join]
  | succ k ih =>
    constructor
    · intro eq i hi
      obtain ⟨old,last⟩ := List.append_inj' (s₁:=join f k) (s₂:=join g k) eq (h k)
      by_cases c : i = k
      · exact c ▸ last
      · exact ih.mp old i (by omega)
    · intro eq
      rw [join,join,ih.mpr (fun i hi => eq i (by omega)),eq k (by omega)]

def periodic {α : Type} (n : Nat) (f : Nat → α) := ∀ i, f (i+n) = f i

theorem one_cycle {X Y : Nat → Word} {n : Nat} (pos : 0 < n)
    (hx : periodic n X) (hy : periodic n Y)
    (sizes : ∀ i, (X i).length = (Y i).length)
    (eq : join (left X Y n) n = join (right X Y n) n) :
    ∀ a b, (X a).length = (X b).length := by
  have align : ∀ i, (left X Y n i).length = (right X Y n i).length := by
    intro i
    simp only [left,right,List.length_append,sizes]
    omega
  have h := (split align n).mp eq
  apply all_equal pos hx (Y:=Y)
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : i < n
    · exact h i b
    · let k := i-n
      have old := ih k (by dsimp [k]; omega)
      rw [show i = k+n by dsimp [k]; omega]
      unfold left right
      rw [Nat.add_mod_right,show k+n+1 = k+1+n by omega,hx k,hx (k+1),hy k,hy (k+1)]
      exact old

/- Feasible auxiliary words for prescribed lengths iff the lengths agree.
   The original words are never used by this new equation. -/
def feasible (n : Nat) (U : Nat → Word) : Prop :=
  ∃ X Y : Nat → Word, periodic n X ∧ periodic n Y ∧
    (∀ i, (X i).length = (U i).length ∧ (U i).length = (Y i).length) ∧
    join (left X Y n) n = join (right X Y n) n

theorem exact_lengths (n : Nat) (pos : 0 < n) (U : Nat → Word) :
    feasible n U ↔ ∀ a b, (U a).length = (U b).length := by
  constructor
  · rintro ⟨X,Y,hx,hy,sizes,eq⟩ a b
    rw [← (sizes a).1,← (sizes b).1]
    exact one_cycle pos hx hy (fun i => (sizes i).1.trans (sizes i).2) eq a b
  · intro h
    let X : Nat → Word := fun _ => List.replicate (U 0).length false
    refine ⟨X,X,fun _ => rfl,fun _ => rfl,?_,rfl⟩
    intro i
    simp only [X,List.length_replicate]
    exact ⟨h 0 i,h i 0⟩

#print axioms split
#print axioms one_cycle
#print axioms exact_lengths
end Ring192
