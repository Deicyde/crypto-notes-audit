import Std

namespace Weights213.Examples

/-- List model of submultiset sums, with multiplicity, reduced modulo q. -/
def IsAdditiveBasis (q : Nat) (B : List Nat) : Prop :=
  ∀ g : Fin q, ∃ U : List Nat, U.Sublist B ∧ U.sum % q = g.val

/-- Here H consists of the residues divisible by the subgroup index M. -/
def outside (M : Nat) (B : List Nat) : Nat := B.countP (fun x => x % M != 0)

def choices : List Nat → List (List Nat)
  | [] => [[]]
  | v::vs => choices vs ++ (choices vs).map (v :: ·)

theorem choices_iff (U B : List Nat) : U ∈ choices B ↔ U.Sublist B := by
  induction B generalizing U with
  | nil =>
    constructor
    · intro h
      have eq := List.mem_singleton.mp h
      subst U
      exact .slnil
    · intro h
      cases h
      exact List.mem_singleton.mpr rfl
  | cons v vs ih =>
    rw [choices, List.mem_append, List.mem_map, List.sublist_cons_iff]
    simp only [ih]
    constructor
    · rintro (h | ⟨r, h, eq⟩)
      · exact .inl h
      · exact .inr ⟨r, eq.symm, h⟩
    · rintro (h | ⟨r, eq, h⟩)
      · exact .inl h
      · exact .inr ⟨r, h, eq.symm⟩

def covers (q : Nat) (B : List Nat) : Bool :=
  (List.finRange q).all fun g => (choices B).any fun U => U.sum % q == g.val

theorem covers_iff (q : Nat) (B : List Nat) : covers q B = true ↔ IsAdditiveBasis q B := by
  simp [covers, List.all_eq_true, List.any_eq_true, choices_iff, IsAdditiveBasis]

/-- Direct coefficient update for multiplication by X^v - 1, with values
represented by the least nonnegative residues. -/
def coeff (p q : Nat) : List Nat → Nat → Nat
  | [], g => if g = 0 then 1 % p else 0
  | v::vs, g => (coeff p q vs ((g+q-v%q)%q) + p - coeff p q vs g) % p

def constantNonzero (p q : Nat) (B : List Nat) : Bool :=
  let c := coeff p q B 0
  c != 0 && (List.range q).all fun g => coeff p q B g == c

/-- Ordinary coverage can depend on unit representatives. In particular
a covering input need not contain any signed certificate. -/
theorem fixed_only : IsAdditiveBasis 8 [1,1,3,3] ∧ ¬IsAdditiveBasis 8 [1,1,1,1] ∧
    ∀ U : List Nat, U.Sublist [1,1,3,3] → constantNonzero 2 8 U = false := by
  rw [← covers_iff, ← covers_iff]
  have check : (choices [1,1,3,3]).all (fun U => !(constantNonzero 2 8 U)) = true := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro U h
  simpa using List.all_eq_true.mp check U ((choices_iff ..).mpr h)

/-- All possible unit changes of the three selected positions modulo eight. -/
theorem every_lift :
    [1,3,5,7].all (fun x => [2,6].all (fun y =>
      covers 8 [x,y,4] && constantNonzero 2 8 [x,y,4])) = true := by
  decide +kernel

theorem odd_prime :
    IsAdditiveBasis 9 [1,2,3,3] ∧ ∀ g : Fin 9, coeff 3 9 [1,2,3,3] g.val = 2 := by
  rw [← covers_iff]
  decide +kernel

def tight : List Nat := [1,2,2,2,2,4,4,4,4,4,4,4,4]

theorem tight_profile :
    outside 2 tight = 1 ∧ outside 4 tight = 5 ∧ outside 8 tight = 13 ∧
    outside 4 [1,2,4] = 2 ∧ outside 8 [1,2,4] = 3 := by
  decide +kernel

/-- A normalized pool uses the weights themselves as the residues.
At a subgroup index M, each large weight is a multiple of M. -/
def Chain (M : Nat) (B : List Nat) : Prop := ∀ w ∈ B, w < M ∨ M ∣ w

def low (M : Nat) (B : List Nat) : Nat :=
  (B.map (fun w => if w < M then w else 0)).sum

variable {q M : Nat} {B C : List Nat}

theorem low_mod (chain : Chain M B) : B.sum % M = low M B % M := by
  induction B with
  | nil => rfl
  | cons w B ih =>
    have step := ih (fun v hv => chain v (List.mem_cons_of_mem _ hv))
    have hw := chain w List.mem_cons_self
    have first : w % M = (if w < M then w else 0) % M := by
      split
      · rfl
      · rename_i h
        rw [Nat.mod_eq_zero_of_dvd (hw.resolve_left h), Nat.zero_mod]
    rw [List.sum_cons, show low M (w :: B) = (if w < M then w else 0) + low M B by
      simp [low], Nat.add_mod, first, step, ← Nat.add_mod]

theorem low_mono (M : Nat) (sub : C.Sublist B) : low M C ≤ low M B := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    simp only [low, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | cons_cons a _ ih =>
    simp only [low, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem low_perm (M : Nat) (perm : B.Perm C) : low M B = low M C := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [low, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
  | swap _ _ _ => simp only [low, List.map_cons, List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem normalized_need (chain : Chain M B) (positive : 0 < M) (size : 0 < q)
    (divides : M ∣ q) (cover : IsAdditiveBasis q B) : M-1 ≤ low M B := by
  have le := Nat.le_of_dvd size divides
  obtain ⟨U, sub, target⟩ := cover ⟨M-1, by omega⟩
  change U.sum % q = M-1 at target
  have goal : low M U % M = M-1 := by
    rw [← low_mod (B := U) (fun w hw => chain w (sub.subset hw)),
      ← Nat.mod_mod_of_dvd U.sum divides, target, Nat.mod_eq_of_lt (by omega)]
  have h := Nat.mod_le (low M U) M
  exact Nat.le_trans (goal ▸ h) (low_mono M sub)

/-- The concatenated selections must use disjoint positions. Reordering
the selected occurrences has no effect on the prefix mass. -/
theorem several_need (parts : List (List Nat)) (positive : 0 < M) (size : 0 < q)
    (divides : M ∣ q) (uses : parts.flatten.Perm C) (sub : C.Sublist B)
    (all : ∀ S ∈ parts, Chain M S ∧ IsAdditiveBasis q S) :
    parts.length * (M-1) ≤ low M B := by
  apply Nat.le_trans _ (low_mono M sub)
  rw [← low_perm M uses]
  clear uses sub
  induction parts with
  | nil => simp
  | cons S ss ih =>
    obtain ⟨chain, cover⟩ := all S List.mem_cons_self
    have need := normalized_need chain positive size divides cover
    have rest := ih (fun v hv => all v (List.mem_cons_of_mem _ hv))
    rw [List.length_cons, Nat.succ_mul, List.flatten_cons,
      show low M (S ++ ss.flatten) = low M S + low M ss.flatten by simp [low]]
    omega

#print axioms low_mod
#print axioms low_mono
#print axioms low_perm
#print axioms normalized_need
#print axioms several_need

#print axioms choices_iff
#print axioms covers_iff
#print axioms fixed_only
#print axioms every_lift
#print axioms odd_prime
#print axioms tight_profile

end Weights213.Examples
