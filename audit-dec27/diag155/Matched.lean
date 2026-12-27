import Std

/-! Finite algebra and matching certificates for the permanent in Note 155.
A pair (i,j) assigns original row i to the selected column j+d.
The second coordinates must permute the first ones. -/
namespace Matched155

def weight (t u v : Int) := (u + v - t)^2
def loss (p : Int × Int) := (p.1-p.2)^2

theorem exchange (t d i j : Int) :
    2 * (weight t i (j+d) + loss (i,j)) =
      weight t i (i+d) + weight t j (j+d) := by
  simp only [weight, loss]
  grind

def select (t d : Int) (ps : List (Int × Int)) :=
  (ps.map (fun p => weight t p.1 (p.2+d))).sum

def straight (t d : Int) (is : List Int) :=
  (is.map (fun i => weight t i (i+d))).sum

theorem balance (t d : Int) (ps : List (Int × Int)) :
    2 * (select t d ps + (ps.map loss).sum) =
      straight t d (ps.map Prod.fst) + straight t d (ps.map Prod.snd) := by
  induction ps with
  | nil => simp [select,straight]
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    have e := exchange t d i j
    simp only [select,straight,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem loss_pos (i j : Int) (h : i ≠ j) : 0 < loss (i,j) := by
  have : i-j ≠ 0 := by omega
  simp only [loss, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rcases Int.lt_or_gt_of_ne this with h'|h'
  · exact Int.mul_pos_of_neg_of_neg h' h'
  · exact Int.mul_pos h' h'

theorem loss_criterion (ps : List (Int × Int)) :
    0 ≤ (ps.map loss).sum ∧ ((ps.map loss).sum = 0 ↔ ∀ p ∈ ps, p.1 = p.2) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons]
    by_cases h : p.1 = p.2
    · have e : loss p = 0 := by simp [loss,h]
      simp [e,h,ih.1,ih.2]
    · have := loss_pos _ _ h
      change 0 < loss p at this
      simp only [h, false_and, iff_false]
      omega

theorem straight_perm (t d : Int) {u v : List Int} (e : u.Perm v) : straight t d u = straight t d v := by
  induction e with
  | nil => rfl
  | cons a h ih => simp only [straight,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]
  | swap a b l => simp only [straight,List.map_cons,List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem unique_highest (t d : Int) (ps : List (Int × Int))
    (perm : (ps.map Prod.fst).Perm (ps.map Prod.snd))
    (other : ¬ ∀ p ∈ ps, p.1 = p.2) :
    select t d ps < straight t d (ps.map Prod.fst) := by
  have e : straight t d (ps.map Prod.fst) = straight t d (ps.map Prod.snd) :=
    straight_perm t d perm
  have := balance t d ps
  have h := loss_criterion ps
  have nz := mt h.2.mp other
  omega

/-! Extract a square-free coefficient using differences of evaluations at
Boolean assignments. The list of terms can include negative coefficients,
repeated terms, and repeated variables inside each term. -/
section
variable {V : Type}

noncomputable def hit (T : List V) (u : V → Prop) : Int := by
  classical
  exact if ∀ i ∈ T, u i then 1 else 0

def diff : List V → ((V → Prop) → Int) → (V → Prop) → Int
  | [], f => f
  | i::s, f => fun u => diff s f (fun j => j = i ∨ u j) - diff s f (fun j => j ≠ i ∧ u j)

theorem diff_hit (S T : List V) (nd : S.Nodup) (u : V → Prop) :
    diff S (hit T) u =
    open Classical in
    if (∀ i ∈ S, i ∈ T) ∧ (∀ i ∈ T, i ∈ S ∨ u i) then 1 else 0 := by
  classical
  induction S generalizing u with
  | nil => simp [diff,hit]
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp nd
    simp only [diff, ih hs]
    by_cases h : i ∈ T
    · have no : ¬((∀ a ∈ s, a ∈ T) ∧ (∀ a ∈ T, a ∈ s ∨ a ≠ i ∧ u a)) := by
        intro e
        exact (e.2 i h).elim hi (fun q => q.1 rfl)
      rw [ite_eq_right no, Int.sub_zero]
      congr 1
      apply propext
      simp only [List.mem_cons]
      grind
    · have eq : (∀ j ∈ T, j ∈ s ∨ j = i ∨ u j) ↔ (∀ j ∈ T, j ∈ s ∨ j ≠ i ∧ u j) := by
        grind
      simp [h,eq]
      split <;> decide

noncomputable def evaluate : List (Int × List V) → (V → Prop) → Int
  | [], _ => 0
  | (c,T)::ts, u => c * hit T u + evaluate ts u

theorem linear (S : List V) (f g : (V → Prop) → Int) (c : Int) (u : V → Prop) :
    diff S (fun x => c * f x + g x) u = c * diff S f u + diff S g u := by
  induction S generalizing u with
  | nil => rfl
  | cons i s ih =>
    simp only [diff, ih]
    grind

theorem zero_diff (S : List V) (u : V → Prop) :
    diff S (fun _ => 0) u = 0 := by
  induction S generalizing u with
  | nil => rfl
  | cons i s ih => simp only [diff,ih,Int.sub_zero]

noncomputable def coeff (S : List V) : List (Int × List V) → Int
  | [] => 0
  | (c,T)::ts => open Classical in
    (if (∀ i ∈ S, i ∈ T) ∧ (∀ i ∈ T, i ∈ S) then c else 0) + coeff S ts

theorem extract (S : List V) (nd : S.Nodup) (ts : List (Int × List V)) :
    diff S (evaluate ts) (fun _ => False) = coeff S ts := by
  induction ts with
  | nil => exact zero_diff S _
  | cons p ts ih =>
    obtain ⟨c,T⟩ := p
    change diff S (fun x => c * hit T x + evaluate ts x) _ = _
    rw [linear,ih,diff_hit _ _ nd,coeff]
    split <;> split <;> grind

theorem zero_coeff (ts : List (Int × List V)) (e : ∀ u, evaluate ts u = 0)
    (S : List V) (nd : S.Nodup) : coeff S ts = 0 := by
  rw [← extract S nd ts, funext e]
  exact zero_diff _ _
end

/-! In the second matrix set all entries of parity opposite to h-1 to one.
An even order is automatically matched. At odd order a single even-even
one suffices. Witnesses are injections between two equally sized sets. -/

def HasMatch (h : Nat) (C : Nat → Nat → Prop) : Prop :=
  ∃ p : Nat → Nat, (∀ i < h, p i < h ∧ C i (p i)) ∧
    ∀ i < h, ∀ j < h, p i = p j → i = j

theorem matched_even (m : Nat) (C : Nat → Nat → Prop)
    (fill : ∀ i < 2*m, ∀ j < 2*m, i%2 = j%2 → C i j) :
    HasMatch (2*m) C := by
  exact ⟨id, fun i h => ⟨h, fill i h i h rfl⟩, fun _ _ _ _ e => e⟩

/-- One designated even-to-even pair, with all other images across the two parity classes. -/
def arrange (r s i : Nat) : Nat :=
  if i = 2*r then 2*s else
  if i%2 = 0 then (if i < 2*r then i+1 else i-1)
  else (if i < 2*s then i-1 else i+1)

theorem arrange_ok (m r s i : Nat) (hr : r ≤ m) (hs : s ≤ m) (hi : i ≤ 2*m) :
    arrange r s i ≤ 2*m ∧ (i = 2*r ∧ arrange r s i = 2*s ∨ i%2 ≠ arrange r s i%2) := by
  unfold arrange
  repeat first | omega | split

theorem arrange_inverse (r s i : Nat) : arrange s r (arrange r s i) = i := by
  unfold arrange
  repeat first | omega | split

theorem matched_odd (m r s : Nat) (hr : r ≤ m) (hs : s ≤ m) (C : Nat → Nat → Prop)
    (fill : ∀ i < 2*m+1, ∀ j < 2*m+1, i%2 ≠ j%2 → C i j)
    (one : C (2*r) (2*s)) : HasMatch (2*m+1) C := by
  refine ⟨arrange r s, ?_, ?_⟩
  · intro i hi
    have ⟨b, disj⟩ := arrange_ok m r s i hr hs (by omega)
    refine ⟨by omega, ?_⟩
    rcases disj with ⟨e,f⟩ | g
    · rw [f,e]; exact one
    · exact fill _ hi _ (by omega) g
  · intro i _ j _ e
    exact (arrange_inverse r s i).symm.trans ((congrArg _ e).trans (arrange_inverse r s j))

/-- The two outer rows of the minor of offset h-3 are even, with
only one possibly odd column. They cannot choose distinct columns
when all even-even entries vanish. -/
theorem blocked (m : Nat) (hm : 1 ≤ m) (C : Nat → Nat → Prop)
    (none : ∀ i j, i%2 = 0 → j%2 = 0 → ¬ C i j)
    (a b : Nat) (ha : 2*m-2 ≤ a ∧ a ≤ 2*m) (hb : 2*m-2 ≤ b ∧ b ≤ 2*m)
    (p : C 0 a) (q : C 2 b) : a = b := by
  have x : a%2 ≠ 0 := fun e => none 0 a rfl e p
  have y : b%2 ≠ 0 := fun e => none 2 b rfl e q
  omega

#print axioms balance
#print axioms unique_highest
#print axioms diff_hit
#print axioms extract
#print axioms zero_coeff
#print axioms matched_even
#print axioms arrange_ok
#print axioms arrange_inverse
#print axioms matched_odd
#print axioms blocked

end Matched155
