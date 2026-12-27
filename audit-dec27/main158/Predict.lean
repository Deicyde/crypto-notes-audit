import Blocks

namespace RangeAvoidance.Stack

def budget (m : Nat) : Nat := 2^m / m

theorem budget_step {m : Nat} (big : 3 ≤ m) (room : m ≤ budget m) :
    budget m + 1 ≤ budget (m+1) := by
  have e := Nat.mul_le_mul_left (budget m) big
  have le : budget m * m ≤ 2^m := Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le (show 0 < m+1 by omega)).mpr
  rw [Nat.pow_succ, Nat.mul_succ, Nat.succ_mul]
  omega

theorem enough {m : Nat} (big : 4 ≤ m) : m ≤ budget m := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le big
  clear big
  induction i with
  | zero => decide
  | succ i h => exact Nat.le_trans (Nat.succ_le_succ h) (budget_step (by omega) h)

theorem rising {m n : Nat} (big : 4 ≤ m) (lt : m < n) : budget m < budget n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lt
  clear lt
  induction i with
  | zero => exact budget_step (by omega) (enough big)
  | succ i ih => exact Nat.lt_trans ih (budget_step (by omega) (enough (by omega)))

def iter (f : Oracle → Oracle) : Nat → Oracle
  | 0 => fun _ => false
  | n+1 => f (iter f n)

theorem fixed (f : Oracle → Oracle)
    (locality : ∀ w A B, (∀ u, u.length < w.length → A u = B u) → f A w = f B w) :
    ∃ B : Oracle, ∀ w, B w = f B w := by
  have agree (n : Nat) : ∀ w : List Bool, w.length < n → ∀ j, n ≤ j → iter f n w = iter f j w := by
    induction n with
    | zero => intro w lt; omega
    | succ n ih =>
      intro w lt j le
      cases j with
      | zero => omega
      | succ j => exact locality w _ _ fun u hu => ih u (by omega) j (by omega)
  let B (w : List Bool) := iter f (w.length + 1) w
  refine ⟨B,fun w => locality w (iter f w.length) B ?_⟩
  intro u hu
  exact (agree (u.length+1) u (by omega) w.length hu).symm

abbrev Predictor := (m : Nat) → Oracle → Bits (budget m - m) → Table m

def Local (P : Predictor) (N : Nat) :=
  ∀ m, N ≤ m → ∀ A B : Oracle, (∀ w, w.length < 3*budget m → A w = B w) → P m A = P m B

def mark (P : Predictor) (N : Nat) (A : Oracle) (w : List Bool) : Prop :=
  ∃ m, N ≤ m ∧ ∃ (i : Bits (budget m - m)) (x : Bits m),
    w = word (2*budget m) i x ∧ P m A i x = true

theorem width {m : Nat} (big : 4 ≤ m) (i : Bits (budget m - m)) (x : Bits m) :
    (word (2*budget m) i x).length = 3*budget m := by
  have := enough big
  simp [word]
  omega

theorem record_all {P : Predictor} {N : Nat} (large : 4 ≤ N) (hp : Local P N) :
    ∃ B : Oracle, ∀ m, N ≤ m → ∀ (i : Bits (budget m - m)) (x : Bits m),
      B (word (2*budget m) i x) = P m B i x := by
  classical
  let f (A : Oracle) (w : List Bool) := decide (mark P N A w)
  have mono (w : List Bool) (A B : Oracle) (same : ∀ u, u.length < w.length → A u = B u) :
      mark P N A w → mark P N B w := by
    rintro ⟨m,h,i,x,rfl,hx⟩
    rw [hp m h A B (by rw [width (by omega)] at same; exact same)] at hx
    exact ⟨m,h,i,x,rfl,hx⟩
  have locality : ∀ (w : List Bool) (A B : Oracle), (∀ u, u.length < w.length → A u = B u) →
      f A w = f B w := by
    intro w A B same
    simp only [f,decide_eq_decide]
    exact ⟨mono w A B same, mono w B A fun u hu => (same u hu).symm⟩
  obtain ⟨B,write⟩ := fixed f locality
  refine ⟨B,?_⟩
  intro m hm i x
  rw [write]
  apply Bool.eq_iff_iff.mpr
  simp only [f,decide_eq_true_iff]
  constructor
  · rintro ⟨n,hn,j,y,h,hit⟩
    have eq := congrArg List.length h
    rw [width (by omega),width (by omega)] at eq
    have : m = n := by
      by_cases h₁ : m < n
      · have := rising (by omega) h₁; omega
      by_cases h₂ : n < m
      · have := rising (by omega) h₂; omega
      omega
    subst n
    obtain ⟨rfl,rfl⟩ := word_inj h
    exact hit
  · exact fun hit => ⟨m,hm,i,x,rfl,hit⟩

/-- One oracle defeats every prediction at every length starting at N. -/
theorem all_lengths {N : Nat} (large : 4 ≤ N) (H : (m : Nat) → Oracle → Table m)
    (miss : ∀ m, N ≤ m → Outside (H m) (budget m))
    (P : Predictor) (hp : Local P N) :
    ∃ B : Oracle, ∀ m, N ≤ m → ∀ i, H m B ≠ P m B i := by
  obtain ⟨B,write⟩ := record_all large hp
  refine ⟨B,?_⟩
  intro m hm i
  have := enough (m := m) (by omega)
  have different := forbidden (z := 2*budget m) (miss m hm) B i (by omega) (by omega)
  rw [show (fun x => B (word (2*budget m) i x)) = P m B i from funext (write m hm i)] at different
  exact different

#print axioms budget_step
#print axioms enough
#print axioms rising
#print axioms fixed
#print axioms width
#print axioms record_all
#print axioms all_lengths
end RangeAvoidance.Stack
