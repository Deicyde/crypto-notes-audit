import Std

/- The marker indexed by i is 00, then i+1 ones, then 01.
   No marker starts strictly inside another, even with an arbitrary tail. -/
namespace Ring192
abbrev Word := List Bool

def mark (i : Nat) : Word :=
  false :: false :: (List.replicate (i+1) true ++ [false,true])

theorem mark_length (i : Nat) : (mark i).length = i+5 := by simp [mark]

theorem marker_unique {i j : Nat} {u v : Word} (e : mark i ++ u = mark j ++ v) : i = j := by
  have count (a b : Nat) (h : List.replicate a true ++ false :: true :: u =
      List.replicate b true ++ false :: true :: v) : a = b := by
    induction a generalizing b with
    | zero => cases b <;> simp_all [List.replicate_succ]
    | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
        simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at h
        exact congrArg Nat.succ (ih _ h.2)
  simp only [mark,List.cons_append,List.cons.injEq,List.append_assoc,List.nil_append] at e
  exact Nat.succ.inj (count _ _ e.2.2)

theorem apart {i j k : Nat} {u v : Word} (pos : 0 < k)
    (e : (mark i ++ u).drop k = mark j ++ v) : (mark i).length ≤ k := by
  rw [mark_length]
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp [mark,List.replicate_succ] at e
    | succ k =>
      have h : (List.replicate (i+1) true ++ false :: true :: u).drop k = mark j ++ v := by
        simpa only [mark,List.cons_append,List.drop_succ_cons,List.append_assoc,List.nil_append] using e
      by_cases le : k ≤ i + 1
      · rw [List.drop_append_of_le_length (by simp;exact le),List.drop_replicate] at h
        generalize i+1-k = n at h
        cases n <;> simp [mark,List.replicate_succ] at h
      · by_cases gap : k = i + 2
        · rw [List.drop_append,List.drop_replicate,List.length_replicate,
              show i+1-k = 0 by omega,show k-(i+1) = 1 by omega] at h
          simp [mark] at h
        · omega

def occurs (i m : Nat) (x : Word) := ∃ a b : Word,
  a.length = m ∧ x = a ++ (mark i ++ b)

theorem at_start (x y : Word) (i : Nat) : occurs i x.length (x ++ (mark i ++ y)) :=
  ⟨x,y,rfl,rfl⟩

theorem occurs.extend {i m : Nat} {x : Word} (h : occurs i m x) (z : Word) :
    occurs i m (x ++ z) := by
  obtain ⟨a,b,ha,rfl⟩ := h
  exact ⟨a,b++z,ha,by simp⟩

theorem occurs.len {i m : Nat} {x : Word} (h : occurs i m x) : m < x.length := by
  obtain ⟨a,b,ha,rfl⟩ := h
  simp only [List.length_append,mark_length]
  omega

theorem occurs.drop {i m : Nat} {x : Word} (h : occurs i m x) :
    ∃ b, x.drop m = mark i ++ b := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨b,List.drop_left⟩

theorem before {i j m : Nat} {x y : Word} (h : occurs i m (x ++ (mark j ++ y)))
    (bound : m ≤ x.length) (cond : m = x.length → i ≠ j) :
    occurs i m x := by
  obtain ⟨b,hb⟩ := h.drop
  have atX : (mark i ++ b).drop (x.length-m) = mark j ++ y := by
    rw [← hb,List.drop_drop,Nat.add_sub_of_le bound,List.drop_left]
  have lt : m < x.length := by
    by_cases same : m = x.length
    · rw [same,Nat.sub_self,List.drop_zero] at atX
      exact False.elim (cond same (marker_unique atX))
    · omega
  have width := apart (by omega) atX
  obtain ⟨a,c,ha,eq⟩ := h
  have front := congrArg (List.take x.length) eq
  rw [List.take_left,List.take_append,ha,List.take_append,List.take_of_length_le width,
      List.take_of_length_le (show a.length ≤ x.length by omega)] at front
  exact ⟨a,_,ha,front⟩

#print axioms mark_length
#print axioms marker_unique
#print axioms apart
#print axioms at_start
#print axioms occurs.extend
#print axioms occurs.len
#print axioms occurs.drop
#print axioms before
end Ring192
