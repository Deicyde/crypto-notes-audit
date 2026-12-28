import Std

/-! For each missing period, list the available exchanges that affect it,
    most recent (largest length) first. Zero marks the end of a chain. -/
namespace Pairs181

def tip (xs : List Nat) := xs.headD 0

inductive Path (prev : Nat → Nat) : List Nat → Prop
  | nil : Path prev []
  | step {a : Nat} {xs : List Nat} : 0 < a → prev a = tip xs → Path prev xs → Path prev (a::xs)

variable {prev : Nat → Nat} {xs ys : List Nat}

theorem determined (hx : Path prev xs) (hy : Path prev ys) (h : tip xs = tip ys) : xs = ys := by
  induction hx generalizing ys with
  | nil =>
    cases hy with
    | nil => rfl
    | step pos _ _ => simp [tip] at h; omega
  | @step a xs pos eq _ ih =>
    cases hy with
    | nil => simp [tip] at h; omega
    | @step b ys _ e hs =>
      simp [tip] at h
      subst b
      rw [ih hs (eq.symm.trans e)]

def parity (use : Nat → Bool) : List Nat → Bool
  | [] => false
  | a::xs => use a ^^ parity use xs


def changes (prev : Nat → Nat) (want : Nat → Bool) (a : Nat) := want a ^^ want (prev a)

theorem arbitrary (hx : Path prev xs) (want : Nat → Bool) (z : want 0 = false) :
    parity (changes prev want) xs = want (tip xs) := by
  induction hx with
  | nil => exact z.symm
  | @step a xs _ e _ ih =>
    rw [parity,ih,changes,e]
    change ((want a ^^ want (tip xs)) ^^ want (tip xs)) = want a
    cases want a <;> cases want (tip xs) <;> rfl

theorem empty (hx : Path prev xs) (h : tip xs = 0) (use : Nat → Bool) :
    parity use xs = false := by
  rw [determined hx .nil (by simpa [tip] using h)]
  rfl

/-- Half-turn on the ordinary representatives for an even modulus 2h. -/
def half (h r : Nat) := if r < h then r + h else r - h

theorem modulus (h r : Nat) (bound : r < 2*h) : half h r = (r+h) % (2*h) := by
  unfold half
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem twice (h r : Nat) (bound : r < 2*h) : half h (half h r) = r := by
  unfold half
  split <;> split <;> omega

theorem moves (h r : Nat) (pos : 0 < h) : half h r ≠ r := by
  unfold half
  split <;> omega

variable {ι : Type} (hist : ι → List Nat) (m r s : ι → Nat)

def reads (use : Nat → Bool) (i : ι) :=
  if parity use (hist i) then half (m i / 2) (r i) else r i

def Compatible := ∃ use, ∀ i, reads hist m r use i = s i

def Pairs := ∀ i j, ∃ use, reads hist m r use i = s i ∧ reads hist m r use j = s j

/-- The bit is determined when subtraction of the two representatives is nonzero. -/
theorem observed (paths : ∀ i, Path prev (hist i)) (pos : ∀ i, tip (hist i) ≠ 0 → 2 ≤ m i)
    (i : ι) (use : Nat → Bool) (e : reads hist m r use i = s i) :
    (r i ≠ s i ↔ parity use (hist i) = true) := by
  unfold reads at e
  cases h : parity use (hist i) with
  | false => simp [h] at e; simp [e]
  | true =>
    have a := pos i (fun z => by have := empty (paths i) z use; simp [h] at this)
    have ne := moves (m i / 2) (r i) (by omega)
    simp [h] at e
    simp [← e, Ne.symm ne]

theorem pair_test (paths : ∀ i, Path prev (hist i)) (pos : ∀ i, tip (hist i) ≠ 0 → 2 ≤ m i) :
    Compatible hist m r s ↔ Pairs hist m r s := by
  classical
  constructor
  · rintro ⟨use,h⟩ i j
    exact ⟨use,h i,h j⟩
  intro p
  let want := fun a => decide (∃ i, tip (hist i) = a ∧ r i ≠ s i)
  have z : want 0 = false := by
    apply decide_eq_false
    rintro ⟨i,hi,ne⟩
    obtain ⟨u,e,_⟩ := p i i
    have eq := (observed hist m r s paths pos i u e).mp ne
    rw [empty (paths i) hi u] at eq
    contradiction
  refine ⟨changes prev want,fun i => ?_⟩
  obtain ⟨u,ei,_⟩ := p i i
  have same : want (tip (hist i)) = parity u (hist i) := by
    apply Bool.eq_iff_iff.mpr
    change decide _ = true ↔ _
    rw [decide_eq_true_eq, ← observed hist m r s paths pos i u ei]
    constructor
    · rintro ⟨j,hj,ne⟩
      obtain ⟨v,ej,ek⟩ := p j i
      have flag := (observed hist m r s paths pos j v ej).mp ne
      rw [determined (paths j) (paths i) hj] at flag
      exact (observed hist m r s paths pos i v ek).mpr flag
    · intro ne
      exact ⟨i,rfl,ne⟩
  unfold reads at ei ⊢
  rw [arbitrary (paths i) want z, same]
  exact ei

#print axioms determined
#print axioms arbitrary
#print axioms empty
#print axioms modulus
#print axioms twice
#print axioms moves
#print axioms observed
#print axioms pair_test
end Pairs181
