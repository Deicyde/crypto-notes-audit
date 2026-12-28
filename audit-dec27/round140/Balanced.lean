import Pointer

/-! The cheapest way to pay for h levels in at most r rounds. -/
namespace Round140
open AaronsonAmbainis

def optimum (m h r : ℕ) := r * cost m (h / r) + (h % r) * m ^ (h / r)

theorem extra (m s : ℕ) : cost m (s+1) = cost m s + m^s := by
  induction s with
  | zero => simp [cost]
  | succ s ih =>
    rw [cost, ih, Nat.mul_add, pow_succ', ← Nat.add_assoc]
    exact congrArg (· + m*m^s) (show 1 + m * cost m s = cost m s + m^s from ih)

theorem tangent {m : ℕ} (hm : 1 ≤ m) (a k : ℕ) :
    cost m a + k * m^a ≤ cost m k + a * m^a := by
  rcases Nat.le_total a k with hak|hka
  · induction k, hak using Nat.le_induction with
    | base => exact le_rfl
    | succ k hak ih =>
      have e := Nat.pow_le_pow_right hm hak
      rw [extra,Nat.succ_mul]
      omega
  · suffices aux : ∀ b, k ≤ b → b ≤ a → cost m b + k * m^a ≤ cost m k + b * m^a from
      aux a hka le_rfl
    intro b hkb
    induction b,hkb using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b hkb ih =>
      intro hba
      have e := Nat.pow_le_pow_right hm (show b ≤ a by omega)
      have f := ih (by omega)
      rw [extra,Nat.succ_mul]
      omega

theorem support_line {m : ℕ} (hm : 1 ≤ m) (a r : ℕ) (L : List ℕ) (le : L.length ≤ r) :
    r * cost m a + L.sum * m^a ≤ (L.map (cost m)).sum + r * (a * m^a) := by
  induction L generalizing r with
  | nil =>
    have h := tangent hm a 0
    simp only [cost, Nat.zero_mul,Nat.add_zero,Nat.zero_add] at h
    simpa using Nat.mul_le_mul_left r h
  | cons k K ih =>
    cases r with
    | zero => simp at le
    | succ r =>
      have h := ih r (by simpa using le)
      have e := tangent hm a k
      simp only [List.sum_cons,List.map_cons,Nat.succ_mul,Nat.add_mul]
      omega

theorem cheapest {m h s q r : ℕ} (hm : 1 ≤ m) (_hr : 0 < r) (hs : s ≤ r)
    (hL : Feasible m h s q) : optimum m h r ≤ q := by
  obtain ⟨L,len,sum,price⟩ := hL
  have b := support_line hm (h/r) r L (len.trans_le hs)
  rw [sum,← Nat.mul_assoc] at b
  have e : h * m^(h/r) = h%r * m^(h/r) + r*(h/r)*m^(h/r) := by
    rw [← Nat.add_mul,Nat.mod_add_div]
  rw [e] at b
  unfold optimum
  omega

theorem gap {m h s q : ℕ} (hm : 1 ≤ m) (hs : s < h)
    (hL : Feasible m h s q) : m+h ≤ q+1 := by
  obtain ⟨L,len,sum,price⟩ := hL
  have b := support_line hm 1 s L len.le
  simp only [sum,pow_one,cost,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.one_mul] at b
  have e := Nat.mul_le_mul_right (m-1) hs
  rw [Nat.mul_sub,Nat.mul_sub,Nat.succ_mul,Nat.mul_one,Nat.mul_one] at e
  have es := Nat.mul_le_mul_left s hm
  have eh := Nat.mul_le_mul_left h hm
  omega

theorem schedule (m h r : ℕ) (hr : 0 < r) :
    Feasible m h r (optimum m h r) := by
  let a := h/r
  let b := h%r
  have hb : b ≤ r := (Nat.mod_lt h hr).le
  have eq : r - b + b = r := Nat.sub_add_cancel hb
  refine ⟨List.replicate (r-b) a ++ List.replicate b (a+1), by simp [eq],?_,?_⟩
  · simp only [List.sum_append,List.sum_replicate,smul_eq_mul]
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_mul,eq,Nat.add_comm]
    exact Nat.mod_add_div h r
  · simp only [List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,smul_eq_mul]
    rw [extra,Nat.mul_add,← Nat.add_assoc,← Nat.add_mul,eq]
    exact le_rfl

theorem pointer_cost {m h r : ℕ} [NeZero m] (hm : 2 ≤ m) {p : Law (Fin m)}
    {t : QueryTree (space h p) (Path m h)} (sep : t.Separates (mark p) (mark p))
    (hr : 0 < r) (lim : ∀ x, t.rounds x ≤ r) :
    ∃ x : space h p, optimum m h r ≤ t.queries x := by
  obtain ⟨x,hx⟩ := lower hm sep
  exact ⟨x,cheapest (by omega) hr (lim x) hx⟩

theorem necessary {m h q : ℕ} [NeZero m] (hm : 2 ≤ m) {p : Law (Fin m)}
    {t : QueryTree (space h p) (Path m h)} (sep : t.Separates (mark p) (mark p))
    (lim : ∀ x, t.queries x ≤ q) (big : q+1 < m+h) :
    ∃ x : space h p, h ≤ t.rounds x := by
  obtain ⟨x,hx⟩ := lower hm sep
  refine ⟨x,?_⟩
  by_contra! hs
  have e := gap (by omega) hs hx
  have f := lim x
  omega

#print axioms extra
#print axioms tangent
#print axioms support_line
#print axioms cheapest
#print axioms gap
#print axioms schedule
#print axioms pointer_cost
#print axioms necessary
end Round140
