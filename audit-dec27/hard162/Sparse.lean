import Std

/-! Density of the paper's particular witness in Section 7.2.
    No computability or bound on code lengths is needed. -/
namespace Sparse162

abbrev Bits := List Bool
abbrev Language := Bits → Bool
abbrev Code := Bits → Prop

def branch {α : Type} (f : Bits → α) (b : Bool) : Bits → α := fun x => f (b :: x)

def PrefixFree (C : Code) : Prop :=
  ∀ p q, C p → C (p ++ q) → q = []

/-- Write w = 2+i and r = 1+j for the mandatory suffix 1^w 0^r. -/
def tailWord (i j : Nat) : Bits :=
  true :: true :: (List.replicate i true ++ false :: List.replicate j false)

def Restricted (C : Code) (f : Language) : Prop :=
  ∀ x, f x = true → ∃ p i j, C p ∧ x = p ++ tailWord i j

theorem no_empty {C : Code} {f : Language} (h : Restricted C f) : f [] = false := by
  cases e : f [] with
  | false => rfl
  | true =>
    obtain ⟨p, i, j, _, hx⟩ := h [] e
    cases p <;> simp [tailWord] at hx

theorem below_free {C : Code} (p : PrefixFree C) (b : Bool) : PrefixFree (branch C b) :=
  fun u v hu huv => p (b :: u) v hu huv

theorem below_limit {C : Code} {f : Language} (h : Restricted C f) (hc : ¬ C []) (b : Bool) :
    Restricted (branch C b) (branch f b) := by
  intro x hx
  obtain ⟨p, i, j, hp, eq⟩ := h (b :: x) hx
  cases p with
  | nil => exact False.elim (hc hp)
  | cons a p =>
    obtain ⟨rfl, eqTail⟩ := List.cons.inj eq
    exact ⟨p, i, j, hp, eqTail⟩

def words : Nat → List Bits
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem word_count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem word_membership (x : Bits) (n : Nat) : x ∈ words n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih =>
    cases x with
    | nil => simp [words]
    | cons b x => cases b <;> simp [words, ih]

theorem word_unique (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    exact ⟨ih.map _ (fun _ _ h e => h (List.cons.inj e).2),
      ih.map _ (fun _ _ h e => h (List.cons.inj e).2), by
        intro a ha b hb
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
        simp⟩

def hits (f : Language) (n : Nat) : Nat := (words n).countP f

theorem hits_zero (f : Language) : hits f 0 = (f []).toNat := by
  cases e : f [] <;> simp [hits, words, e]

theorem hits_step (f : Language) (n : Nat) :
    hits f (n+1) = hits (branch f false) n + hits (branch f true) n := by
  simp [hits, words, List.countP_map, Function.comp_def]
  rfl

theorem hits_mono (f g : Language) (h : ∀ x, f x = true → g x = true) (n : Nat) :
    hits f n ≤ hits g n := by
  induction n generalizing f g with
  | zero =>
    rw [hits_zero, hits_zero]
    have a := h []
    cases hf : f [] <;> cases hg : g [] <;> simp [hf, hg] at a ⊢
  | succ n ih =>
    rw [hits_step, hits_step]
    exact Nat.add_le_add (ih _ _ fun x => h (false :: x)) (ih _ _ fun x => h (true :: x))

/-- Through length n, the sum of acceptance fractions multiplied by 2^n. -/
def mass (f : Language) : Nat → Nat
  | 0 => hits f 0
  | n+1 => 2 * mass f n + hits f (n+1)

theorem mass_mono (f g : Language) (h : ∀ x, f x = true → g x = true) (n : Nat) :
    mass f n ≤ mass g n := by
  induction n with
  | zero => exact hits_mono f g h 0
  | succ n ih =>
    rw [mass, mass]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 ih) (hits_mono f g h _)

theorem mass_step (f : Language) (h : f [] = false) (n : Nat) :
    mass f (n+1) = mass (branch f false) n + mass (branch f true) n := by
  induction n with
  | zero => simp [mass, hits_step, hits_zero, h]
  | succ n ih =>
    rw [mass, ih, hits_step, mass, mass]
    omega

def zeroes : Language
  | [] => true
  | b :: x => if b then false else zeroes x

def finalRun : Language
  | [] => false
  | b :: x => if b then finalRun x else zeroes x

def requireOne (f : Language) : Language
  | [] => false
  | b :: x => if b then f x else false

def suffix : Language := requireOne (requireOne finalRun)

theorem accepts_suffix (i j : Nat) : suffix (tailWord i j) = true := by
  have z : zeroes (List.replicate j false) = true := by
    induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, zeroes, ih]
  change finalRun (List.replicate i true ++ false :: List.replicate j false) = true
  induction i with
  | zero => exact z
  | succ i ih => simp [List.replicate_succ, finalRun, ih]

theorem root_suffix {C : Code} {f : Language} (pf : PrefixFree C) (h : Restricted C f) (hc : C []) :
    ∀ x, f x = true → suffix x = true := by
  intro x hx
  obtain ⟨p, i, j, hp, rfl⟩ := h x hx
  have empty : p = [] := pf [] p hc hp
  rw [empty]
  exact accepts_suffix _ _

theorem hits_none (n : Nat) : hits (fun _ => false) n = 0 := by simp [hits]

theorem mass_none (n : Nat) : mass (fun _ => false) n = 0 := by
  induction n with
  | zero => exact hits_none 0
  | succ n ih => simp [mass, hits_none, ih]

theorem hits_zeroes (n : Nat) : hits zeroes n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hits_step]
    change hits zeroes n + hits (fun _ => false) n = 1
    rw [ih, hits_none]

theorem hits_finalRun (n : Nat) : hits finalRun n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hits_step]
    change hits zeroes n + hits finalRun n = n+1
    rw [hits_zeroes, ih, Nat.add_comm]

theorem mass_finalRun (n : Nat) : mass finalRun n + n + 2 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mass, hits_finalRun, Nat.pow_succ 2 (n+1)]
    omega

theorem mass_one (f : Language) (n : Nat) : mass (requireOne f) (n+1) = mass f n := by
  rw [mass_step _ rfl]
  change mass (fun _ => false) n + mass f n = _
  rw [mass_none, Nat.zero_add]

theorem suffix_bound (n : Nat) : 2 * mass suffix n ≤ 2^n := by
  match n with
  | 0 => decide
  | 1 => decide
  | m+2 =>
    unfold suffix
    rw [mass_one, mass_one, Nat.pow_succ 2 (m+1)]
    have := mass_finalRun m
    omega

/-- For every finite cutoff the sum of densities is at most one half. -/
theorem sparse {C : Code} {f : Language} (pf : PrefixFree C) (h : Restricted C f) (n : Nat) :
    2 * mass f n ≤ 2^n := by
  induction n generalizing C f with
  | zero => simp [mass, hits_zero, no_empty h]
  | succ n ih =>
    by_cases hc : C []
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (mass_mono f suffix (root_suffix pf h hc) _)) (suffix_bound _)
    · have left := ih (below_free pf false) (below_limit h hc false)
      have right := ih (below_free pf true) (below_limit h hc true)
      rw [mass_step _ (no_empty h), Nat.pow_succ]
      omega

/-- A lower bound on a scaled sum through one cutoff persists to every later cutoff. -/
theorem persist (f : Language) (q k m n : Nat)
    (h : k * 2^m ≤ q * mass f m) (le : m ≤ n) : k * 2^n ≤ q * mass f n := by
  induction le with
  | refl => exact h
  | @step n _ ih =>
    rw [mass, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_left_comm q 2]
    omega

/-- The acceptance density tends to zero. For any integer q ≥ 1,
    after some cutoff it is strictly less than 1/q. -/
theorem vanishes {C : Code} {f : Language} (pf : PrefixFree C) (h : Restricted C f) (q : Nat) :
    ∃ N, ∀ n ≥ N, q * hits f n < 2^n := by
  apply Classical.byContradiction
  intro bad
  have often (N : Nat) : ∃ n ≥ N, 2^n ≤ q * hits f n := by
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨N, fun n hn => ?_⟩
    exact Nat.lt_of_not_ge (fun le => no ⟨n, hn, le⟩)
  have grows (k : Nat) : ∃ n, k * 2^n ≤ q * mass f n := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hn, large⟩ := often (m+1)
      cases n with
      | zero => omega
      | succ n =>
        have prev := persist f q k m n hm (by omega)
        refine ⟨n+1, ?_⟩
        rw [mass, Nat.add_mul, Nat.one_mul, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_left_comm q 2]
        rw [Nat.pow_succ] at large
        omega
  obtain ⟨n, hn⟩ := grows (q+1)
  have bound := sparse pf h n
  have small : mass f n ≤ 2^n := by omega
  have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q) (Nat.two_pow_pos n)
  exact (Nat.not_lt_of_ge (Nat.le_trans hn (Nat.mul_le_mul_left q small))) lt

#print axioms word_count
#print axioms word_membership
#print axioms word_unique
#print axioms hits_finalRun
#print axioms mass_finalRun
#print axioms suffix_bound
#print axioms sparse
#print axioms vanishes
end Sparse162
