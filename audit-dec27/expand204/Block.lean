import Std

/- Independent rational finite-law calculation. A sample list permits repetitions. -/
namespace Affine204
variable {ι : Type}

/-- This is f(x+t) = f(x) + f(t) + f(0) over the two-element field. -/
def Affine (add : ι → ι → ι) (o : ι) (f : ι → Bool) : Prop :=
  ∀ x t, f (add x t) = ((f x ^^ f t) ^^ f o)

private theorem complements (S : List ι) (f : ι → Bool) :
    S.countP f + S.countP (fun x => !f x) = S.length := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    cases e : f a <;> simp [e] <;> omega

/-- A nonzero affine word has at least half the positions set. -/
theorem half_weight {S : List ι} {add : ι → ι → ι} {o : ι} {f : ι → Bool}
    (perm : ∀ t, (S.map (fun x => add x t)).Perm S)
    (aff : Affine add o f) (nz : S.any f = true) : S.length ≤ 2 * S.countP f := by
  by_cases change : ∃ t, f t ≠ f o
  · obtain ⟨t, ht⟩ := change
    have swap : (f ∘ fun x => add x t) = fun x => !f x := by
      funext x
      rw [Function.comp_apply, aff]
      cases a : f t <;> cases b : f o <;> cases f x <;> simp_all
    have eqn := (perm t).countP_eq f
    rw [List.countP_map, swap] at eqn
    have eq := complements S f
    omega
  · obtain ⟨a, _, ha⟩ := List.any_eq_true.mp nz
    have constant (x) : f x = f o := by
      apply Classical.byContradiction
      intro ne
      exact change ⟨x, ne⟩
    have full := List.countP_eq_length.mpr
      (show ∀ i ∈ S, f i = true from fun i _ => (constant i).trans ((constant a).symm.trans ha))
    omega

def ones (S : List ι) (samples : List (ι → Bool)) : Nat :=
  (samples.map (fun f => S.countP f)).sum

private theorem add_position (x : ι) (S : List ι) (samples : List (ι → Bool)) :
    ones (x :: S) samples = ones S samples + samples.countP (fun f => f x) := by
  induction samples with
  | nil => rfl
  | cons f samples ih =>
    unfold ones at *
    simp only [List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    omega

private theorem upper (S : List ι) (samples : List (ι → Bool))
    (marginal : ∀ x ∈ S, 8 * samples.countP (fun f => f x) ≤ samples.length) :
    8 * ones S samples ≤ S.length * samples.length := by
  induction S with
  | nil =>
    have zero : ones ([] : List ι) samples = 0 := by
      clear marginal
      induction samples with
      | nil => rfl
      | cons f samples ih => unfold ones at *; rw [List.map_cons, List.sum_cons, ih]; rfl
    simp [zero]
  | cons a S ih =>
    have bound := ih fun x hx => marginal x (List.mem_cons.mpr (Or.inr hx))
    have head := marginal a (List.mem_cons.mpr (Or.inl rfl))
    rw [add_position, List.length_cons, Nat.succ_mul S.length samples.length]
    omega

private theorem lower {S : List ι} {add : ι → ι → ι} {o : ι} (samples : List (ι → Bool))
    (perm : ∀ t, (S.map (fun x => add x t)).Perm S)
    (aff : ∀ f ∈ samples, Affine add o f) :
    S.length * samples.countP (fun f => S.any f) ≤ 2 * ones S samples := by
  induction samples with
  | nil => simp [ones]
  | cons f samples ih =>
    have bound := ih fun g hg => aff g (List.mem_cons.mpr (Or.inr hg))
    have head := aff f (List.mem_cons.mpr (Or.inl rfl))
    rw [List.countP_cons, Nat.mul_add]
    unfold ones at *
    simp only [List.map_cons, List.sum_cons]
    by_cases nz : S.any f = true
    · have hw := half_weight perm head nz
      rw [ite_eq_left nz, Nat.mul_one]
      omega
    · simp [nz]
      omega

/-- From a word vanishing on S, leaving that set of words means exactly
    that the added step has some 1 in S. Only the flip marginals are used. -/
theorem exit_at_most_quarter {S : List ι} {add : ι → ι → ι} {o : ι}
    (samples : List (ι → Bool)) (nonempty : 0 < S.length)
    (perm : ∀ t, (S.map (fun x => add x t)).Perm S)
    (aff : ∀ f ∈ samples, Affine add o f)
    (marginal : ∀ x ∈ S, 8 * samples.countP (fun f => f x) ≤ samples.length) :
    4 * samples.countP (fun f => S.any f) ≤ samples.length := by
  have lo := lower samples perm aff
  have hi := upper S samples marginal
  apply Nat.le_of_mul_le_mul_left _ nonempty
  rw [← Nat.mul_assoc, Nat.mul_comm S.length 4, Nat.mul_assoc]
  omega

/- Count transitions from a uniform starting vertex, using the same finite
   list of moves at every vertex. Include loops and repetitions. -/
variable {W B : Type}

def stepsIn (vertices : List W) (moves : List B) (step : W → B → W) (inside : W → Bool)
    (target : W → Bool) : Nat :=
  (vertices.map (fun x => if inside x then moves.countP (fun b => target (step x b)) else 0)).sum

theorem row_partition (vertices : List W) (moves : List B) (step : W → B → W) (inside : W → Bool) :
    stepsIn vertices moves step inside inside +
      stepsIn vertices moves step inside (fun y => !inside y) =
    vertices.countP inside * moves.length := by
  induction vertices with
  | nil => simp [stepsIn]
  | cons x vertices ih =>
    have row := complements moves (fun b => inside (step x b))
    unfold stepsIn at *
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.countP_cons, Nat.add_mul]
    cases inside x <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul] at ih ⊢ <;>
      omega

/-- After clearing denominators, stability ≤ (1/4) · density if and only if
    the expansion of this same set is at least 3/4. -/
theorem normalization (vertices : List W) (moves : List B) (step : W → B → W) (inside : W → Bool) :
    4 * stepsIn vertices moves step inside inside ≤ vertices.countP inside * moves.length ↔
    3 * (vertices.countP inside * moves.length) ≤
      4 * stepsIn vertices moves step inside (fun y => !inside y) := by
  have partition := row_partition vertices moves step inside
  omega

/-- Cross-multiplied bounds for ρ = 3/4 and β = 1/(64·9^d). -/
theorem cutoff :
    64 * 3^14 > 4^14 ∧ 64 * 3^15 ≤ 4^15 ∧
    2^53 < 64 * 9^15 ∧ 64 * 9^15 ≤ 2^54 := by decide

/-- Average of one 1, 2q−2 copies of 3/4, and one 9/16, in units of 1/(32q). -/
theorem average (q : Nat) (hq : 1 ≤ q) :
    16 + (2 * q - 2) * 12 + 9 = 24 * q + 1 := by omega

theorem return_denominator : 32 * 2^53 = 2^58 := by decide

#print axioms half_weight
#print axioms exit_at_most_quarter
#print axioms normalization
#print axioms cutoff
#print axioms average
#print axioms return_denominator

end Affine204
