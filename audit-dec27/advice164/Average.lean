import Std

namespace Advice164
variable {F G : Type}

/-- Sum with multiplicity. -/
def total (xs : List F) (w : F → Nat) := (xs.map w).sum

theorem total_add (xs : List F) (a b : F → Nat) :
    total xs (fun x => a x + b x) = total xs a + total xs b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem commute (xs : List F) (ys : List G) (w : F → G → Nat) :
    total xs (fun x => total ys (w x)) =
      total ys (fun y => total xs (fun x => w x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons _ ys ih => simpa [total] using ih
  | cons x xs ih =>
    change total ys (w x) + total xs (fun a => total ys (w a)) =
      total ys (fun y => w x y + total xs (fun a => w a y))
    rw [total_add,ih]

theorem total_lower (xs : List F) (w : F → Nat) (k : Nat)
    (h : ∀ x ∈ xs, k ≤ w x) : xs.length * k ≤ total xs w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have here := h x (List.mem_cons_self ..)
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change (xs.length+1)*k ≤ w x + total xs w
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem total_upper (xs : List F) (w : F → Nat) (k : Nat)
    (h : ∀ x ∈ xs, w x < k) (pos : 0 < xs.length) : total xs w < xs.length*k := by
  induction xs with
  | nil => simp at pos
  | cons x xs ih =>
    have here := h x (List.mem_cons_self ..)
    change w x + total xs w < (xs.length+1)*k
    rw [Nat.add_mul,Nat.one_mul]
    cases xs with
    | nil => simpa [total] using here
    | cons y ys =>
      have rest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (Nat.zero_lt_succ _)
      omega

theorem large_column (xs : List F) (w : F → F → Nat) (k : Nat)
    (pos : 0 < xs.length) (rows : ∀ x ∈ xs, k ≤ total xs (w x)) :
    ∃ y ∈ xs, k ≤ total xs (fun x => w x y) := by
  apply Classical.byContradiction
  intro none
  have upper := total_upper xs (fun y => total xs (fun x => w x y)) k
    (fun y hy => Nat.lt_of_not_ge fun bad => none ⟨y,hy,bad⟩) pos
  rw [← commute] at upper
  exact Nat.not_lt_of_ge (total_lower xs _ k rows) upper

/-- Multiplication by a fixed nonzero element permutes the list.
    This lemma isolates the counting step after applying the inverse
    of the field automorphism. -/
theorem many_scalar_matches [Mul F] [Div F] [DecidableEq F] (xs : List F)
    (pos : 0 < xs.length) (B : F → F) (k : Nat)
    (rows : ∀ a ∈ xs, k ≤ total xs (fun v => if B (a*v) = a*B v then 1 else 0))
    (divide : ∀ a ∈ xs, ∀ v ∈ xs, a*B v = (B v/v)*(a*v))
    (perm : ∀ v ∈ xs, ∀ w : F → Nat, total xs (fun a => w (a*v)) = total xs w) :
    ∃ c, k ≤ total xs (fun x => if B x = c*x then 1 else 0) := by
  obtain ⟨v,hv,h⟩ := large_column xs (fun a v => if B (a*v) = a*B v then 1 else 0) k pos rows
  refine ⟨B v/v,?_⟩
  rw [← perm v hv]
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  unfold total
  refine congrArg List.sum (List.map_congr_left ?_)
  intro a ha
  simp only [divide a ha v hv]

end Advice164

#print axioms Advice164.total_add
#print axioms Advice164.commute
#print axioms Advice164.total_lower
#print axioms Advice164.total_upper
#print axioms Advice164.large_column
#print axioms Advice164.many_scalar_matches
