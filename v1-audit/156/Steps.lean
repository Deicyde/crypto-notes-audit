-- Appended to the pinned definitions of Projection and Step by replay.sh.
open Finset

def uses (f : (Fin M → F) → F) (u : Finset (Fin M)) : Prop :=
  ∀ x y, (∀ i ∈ u, x i = y i) → f x = f y

def src (σ : Projection M M) (i : Fin M) : Fin M := (σ i).elim id (fun _ => i)

theorem pull {f : (Fin M → F) → F} {u : Finset (Fin M)} (h : uses f u)
    (σ : Projection M M) : uses (fun x => f (σ.apply x)) (u.image (src σ)) := by
  intro x y eq
  apply h
  intro i hi
  have aux := eq _ (mem_image_of_mem (src σ) hi)
  cases e : σ i <;> simp [Projection.apply, src, e] at aux ⊢
  exact aux

def stage (a : Fin M) (s : ℕ → Step M) : ℕ → (Fin M → F) → F
  | 0 => fun x => x a
  | d+1 => (s d).apply (stage a s d)

theorem support_bound (a : Fin M) (s : ℕ → Step M) (d : ℕ) :
    ∃ u : Finset (Fin M), #u ≤ 2^d ∧ uses (F := F) (stage a s d) u := by
  induction d with
  | zero =>
    refine ⟨{a}, by simp, ?_⟩
    exact fun x y h => h a (by simp)
  | succ d ih =>
    obtain ⟨u, size, good⟩ := ih
    let l := u.image (src (s d).left)
    let r := u.image (src (s d).right)
    refine ⟨l ∪ r, ?_, ?_⟩
    · have h₁ : #l ≤ #u := card_image_le
      have h₂ : #r ≤ #u := card_image_le
      have h₃ := card_union_le l r
      rw [Nat.pow_succ]; omega
    · intro x y eq
      simp only [stage, Step.apply]
      exact congrArg₂ (s d).combine
        (pull good (s d).left x y (fun i hi => eq i (mem_union_left _ hi)))
        (pull good (s d).right x y (fun i hi => eq i (mem_union_right _ hi)))

/-- Every line varying one particular coordinate contains exactly one
agreement with the sum. The coordinate is independent of the line. -/
theorem agreement (a : Fin M) (s : ℕ → Step M) (d : ℕ) (small : 2^d < M) :
    ∃ i : Fin M, ∀ x : Fin M → F, ∃! z : F,
      stage a s d (Function.update x i z) = ∑ j, Function.update x i z j := by
  obtain ⟨u, bound, good⟩ := support_bound (F := F) a s d
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
    (show #u < #(univ : Finset (Fin M)) by simpa using Nat.lt_of_le_of_lt bound small)
  refine ⟨i, fun x => ?_⟩
  let A := ∑ j ∈ univ.erase i, x j
  have split (z : F) : (∑ j, Function.update x i z j) = A + z := by
    rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
    exact congrArg (· + z) (sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)
  have same (z : F) : stage a s d (Function.update x i z) = stage a s d x :=
    good _ _ fun j hj => Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  simp only [split, same]
  refine ⟨stage a s d x - A, ?_, ?_⟩
  · exact (add_sub_cancel ..).symm
  · intro z hz
    rw [hz, add_sub_cancel_left]

/-- The permitted step in the paper, evaluated at arbitrary field points. -/
theorem point_step (a : Fin M) (x : Fin M → F) :
    let f : (Fin M → F) → F := fun p => p a
    f (fun _ => ∑ j, x j) + f (fun _ => 0) = ∑ j, x j := by
  exact add_zero _

#print axioms point_step
#print axioms support_bound
#print axioms agreement

section General

variable {Seed Table P R : Type}

/-- The operation and both query points can depend on the current point.
The two oracle values are unavailable until these choices have been made. -/
structure Rule (P R : Type) where
  left : P → P
  right : P → P
  combine : P → R → R → R

def Rule.act (r : Rule P R) (f : P → R) (x : P) : R :=
  r.combine x (f (r.left x)) (f (r.right x))

variable (base : P → R) (rules : ℕ → Rule P R)
  (sample : Seed → (P → R) → Table) (learn : Seed → Table → P → R)

def compute (seed : Seed) : ℕ → P → R
  | 0 => base
  | j+1 => (rules j).act (learn seed (sample seed (compute seed j)))

/-- Conditional on the simultaneous learner and circuit compression, the
entire induction works for the point-dependent rules. -/
theorem dynamic_induction (I : ℕ) (f : ℕ → P → R) (small : (P → R) → Prop)
    (initial : f 0 = base)
    (next : ∀ j < I, f (j+1) = (rules j).act (f j))
    (learner : ∀ i ≤ I, (∀ j < i, small (f j)) →
      ∃ seed, ∀ j < i, learn seed (sample seed (f j)) = f j)
    (compress : ∀ seed, ∀ i ≤ I, small (compute base rules sample learn seed i)) :
    ∀ i ≤ I, small (f i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨seed, ok⟩ := learner i hi fun j hj => ih j hj (by omega)
    have correct : ∀ j ≤ i, compute base rules sample learn seed j = f j := by
      intro j hj
      induction j with
      | zero => exact initial.symm
      | succ j prev =>
        rw [compute, prev (by omega), ok j (by omega), next j (by omega)]
    rw [← correct i (Nat.le_refl i)]
    exact compress seed i hi

end General

#print axioms dynamic_induction
end MALowerBound
