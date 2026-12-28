import Std

namespace SortingAudit

/-- Binary-output decision by exhaustive search over an h-bit certificate. -/
def exhaustive (h : Nat) (verify : Bool → Nat → Bool) : Bool :=
  (List.range (2^h)).any (verify true)

theorem exhaustive_correct (h : Nat) (verify : Bool → Nat → Bool) (answer : Bool)
    (correct : ∀ b, (∃ j, j < 2^h ∧ verify b j = true) ↔ b = answer) :
    exhaustive h verify = answer := by
  have e : exhaustive h verify = true ↔ true = answer := by
    simpa only [exhaustive, List.any_eq_true, List.mem_range] using correct true
  cases answer <;> simp_all

/-- Integer threshold form. The two inequalities hypothesize the lower bound
    after exhaustive search and the verifier cost bound, respectively. -/
theorem witness_bits (h s n t d : Nat)
    (lb : n * 2^t < 2^h * (s+1)) (ub : s+1 ≤ n * 2^d) : t < h + d := by
  have hn : n * 2^t < n * 2^(h+d) := by
    have := Nat.lt_of_lt_of_le lb (Nat.mul_le_mul_left (2^h) ub)
    rwa [Nat.pow_add, Nat.mul_left_comm n]
  by_cases htd : t ≤ h + d
  · rcases Nat.lt_or_eq_of_le htd with ok | eq
    · exact ok
    · rw [eq] at hn
      exact False.elim (Nat.lt_irrefl _ hn)
  · have gt := Nat.pow_lt_pow_right (a:=2) (by decide) (Nat.lt_of_not_le htd)
    exact False.elim (Nat.not_le_of_gt hn (Nat.mul_le_mul_left n (Nat.le_of_lt gt)))

def Live (pass : Nat → Bool) (d : Nat) : Prop := ∀ b, b < d → pass b = true

theorem live_prefix {p : Nat → Bool} {a d : Nat} (h : Live p a) (le : d ≤ a) :
    Live p d := fun b hb => h b (Nat.lt_of_lt_of_le hb le)

/-- A contribution from a neighbor must survive both prefixes. A terminal
    contribution is on the diagonal and traverses the entire sum prefix. -/
theorem entry_cover (i j g : Nat) (port : Nat → Nat → Nat)
    (row col : Nat → Nat → Bool)
    (sorted : ∀ u v, u ≤ v → port u u ≤ port u v)
    (room : port i i ≤ g)
    (survives : (Live (row i) (port i j) ∧ Live (col j) (port j i)) ∨
      (i = j ∧ Live (row i) g)) :
    Live (row i) (port i i) ∨ Live (col j) (port j j) := by
  rcases survives with ⟨r,c⟩ | ⟨_,r⟩
  · rcases Nat.le_total i j with ij | ji
    · exact .inl (live_prefix r (sorted i j ij))
    · exact .inr (live_prefix c (sorted j i ji))
  · exact .inl (live_prefix r room)

def fac : Nat → Nat
  | 0 => 1
  | n+1 => fac n * (n+1)

theorem fac_le (m k : Nat) (h : k ≤ m) : fac k ≤ m^k := by
  induction k with
  | zero => simp [fac]
  | succ k ih =>
    rw [fac, Nat.pow_succ]
    exact Nat.mul_le_mul (ih (by omega)) h

theorem fac_split (m r : Nat) (h : r ≤ m) :
    fac (m+r) ≤ fac m * (2*m)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, fac, Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

theorem distinct_fraction (m : Nat) : 2^m * fac (2*m) ≤ (2*m)^(2*m) := by
  have h := Nat.mul_le_mul_right ((2*m)^m) (fac_le m m (Nat.le_refl m))
  have j := Nat.mul_le_mul_left (2^m) (Nat.le_trans (fac_split m m (Nat.le_refl m)) h)
  rw [← Nat.mul_assoc, ← Nat.mul_pow, ← Nat.pow_add, ← Nat.two_mul] at j
  exact j

end SortingAudit

#print axioms SortingAudit.exhaustive_correct
#print axioms SortingAudit.witness_bits
#print axioms SortingAudit.live_prefix
#print axioms SortingAudit.entry_cover
#print axioms SortingAudit.fac_le
#print axioms SortingAudit.fac_split
#print axioms SortingAudit.distinct_fraction
