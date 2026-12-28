import Std

/- A finite extension proof for tables indexed by their binary address width.
   The entries may be different types at different lengths. Use the subtype
   of promised tables for A k. The circuit lower bound supplies force. -/
namespace SparseLengths
variable {A : Nat → Type}
abbrev Tables (A : Nat → Type) := (k : Nat) → A k

def agrees (X Y : Tables A) (n : Nat) : Prop :=
  ∀ k, k < n → X k = Y k

structure Prefix (B : Tables A) (use : Nat → Prop) where
  table : Tables A
  cut : Nat
  fixed : ∀ k, ¬ use k → table k = B k

variable {B : Tables A} {use : Nat → Prop}
  {bad : Nat → Tables A → Prop}

def passes (bad : Nat → Tables A → Prop) (i : Nat)
    (s t : Prefix B use) : Prop :=
  s.cut < t.cut ∧ agrees s.table t.table s.cut ∧
    ∀ U, agrees t.table U t.cut → bad i U

theorem stable (s : Nat → Prefix B use)
    (h : ∀ i, passes bad i (s i) (s (i+1))) {i j k : Nat}
    (past : k < (s i).cut) (late : i ≤ j) :
    k < (s j).cut ∧ (s i).table k = (s j).table k := by
  induction late with
  | refl => exact ⟨past, rfl⟩
  | @step j _ ih =>
    exact ⟨Nat.lt_trans ih.1 (h j).1, ih.2.trans ((h j).2.1 k ih.1)⟩

theorem diagonal (B : Tables A) (use : Nat → Prop)
    (bad : Nat → Tables A → Prop)
    (force : ∀ i (s : Prefix B use), ∃ t, passes bad i s t) :
    ∃ T : Tables A, (∀ k, ¬ use k → T k = B k) ∧ ∀ i, bad i T := by
  let first : Prefix B use := ⟨B,0,fun _ _ => rfl⟩
  let s : Nat → Prefix B use := Nat.rec first (fun i t => Classical.choose (force i t))
  have h : ∀ i, passes bad i (s i) (s (i+1)) :=
    fun i => Classical.choose_spec (force i (s i))
  have grows (i : Nat) : i ≤ (s i).cut := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (h i).1
  refine ⟨fun k => (s (k+1)).table k, fun k a => (s (k+1)).fixed k a, fun i => ?_⟩
  apply (h i).2.2
  intro k hk
  have e := stable s h hk (show i+1 ≤ i+k+2 by omega)
  have f := stable s h (grows (k+1) : k < (s (k+1)).cut) (show k+1 ≤ i+k+2 by omega)
  exact e.2.trans f.2.symm

-- A query string for table j has length j+1. Freeze table k as well.
theorem cutoff {s j k : Nat} (asked : j+1 ≤ s) :
    j < max s (k+1) ∧ k < max s (k+1) := by omega

def change (T : Tables A) (k : Nat) (z : A k) : Tables A :=
  fun j => if e : k = j then e ▸ z else T j

/-- Each stage gets a failure on an allowed table of index at least i.
    Enumerating each machine repeatedly gives unboundedly many failures.
    A k is already the type of promised tables, so all updates stay legal. -/
theorem on_active (B : Tables A) (use : Nat → Prop)
    (fails : Nat → Nat → Tables A → Prop)
    (available : ∀ n, ∃ k, n ≤ k ∧ use k)
    (reads : ∀ i k, ∃ r, ∀ X Y, agrees X Y r → fails i k X → fails i k Y)
    (localError : ∀ i, ∃ m, ∀ k, m ≤ k → ∀ X, ∃ z : A k, fails i k (change X k z)) :
    ∃ T : Tables A, (∀ k, ¬ use k → T k = B k) ∧
      ∀ i, ∃ k, i ≤ k ∧ use k ∧ fails i k T := by
  apply diagonal B use (fun i T => ∃ k, i ≤ k ∧ use k ∧ fails i k T)
  intro i s
  obtain ⟨m, error⟩ := localError i
  obtain ⟨k, late, ok⟩ := available (i + m + s.cut)
  obtain ⟨z, wrong⟩ := error k (by omega) s.table
  obtain ⟨r, kept⟩ := reads i k
  have off (j : Nat) (no : ¬ use j) : change s.table k z j = B j := by
    have ne : k ≠ j := fun eq => no (eq ▸ ok)
    simpa only [change, dite_eq_right ne] using s.fixed j no
  refine ⟨⟨change s.table k z, max r (k+1), off⟩, ?_, ?_, ?_⟩
  · show s.cut < max r (k+1)
    omega
  · intro j hj
    show s.table j = change s.table k z j
    simp only [change, dite_eq_right (show k ≠ j by omega)]
  · intro U same
    refine ⟨k, by omega, ok, kept _ _ ?_ wrong⟩
    exact fun j lt => same j (Nat.lt_of_lt_of_le lt (Nat.le_max_left _ _))

#print axioms on_active
#print axioms stable
#print axioms diagonal
#print axioms cutoff
end SparseLengths
