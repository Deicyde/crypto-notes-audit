import Std

/-! Highest digits first: block, key, index within the block, payload. -/
namespace Packed145
variable {B W K P n : Nat}

def pair (a : Nat) (x : Fin n) := n*a + x.val

theorem between (a b : Nat) (x : Fin n) (lt : a < b) : pair a x < n*b := by
  have s := Nat.mul_le_mul_left n (show a+1 ≤ b from lt)
  rw [Nat.mul_succ] at s
  unfold pair
  omega

theorem pair_order (a b : Nat) (x y : Fin n) :
    pair a x < pair b y ↔ a < b ∨ (a = b ∧ x < y) := by
  by_cases h : a < b
  · have := between a b x h
    unfold pair at *
    omega
  by_cases g : b < a
  · have := between b a y g
    unfold pair at *
    omega
  have : a = b := by omega
  subst b
  simp [pair, Fin.lt_def]

theorem pair_eq (a b : Nat) (x y : Fin n) :
    pair a x = pair b y ↔ a = b ∧ x = y := by
  rw [show pair a x = pair b y ↔ ¬ pair a x < pair b y ∧ ¬ pair b y < pair a x by omega]
  rw [pair_order,pair_order]
  omega

def number (tag : Fin B) (key : Fin K) (i : Fin W) (payload : Fin P) :=
  pair (pair (pair tag.val key) i) payload

theorem within_word (t : Fin B) (k : Fin K) (i : Fin W) (v : Fin P) :
    number t k i v < P*(W*(K*B)) :=
  between _ _ v (between _ _ i (between _ _ k t.isLt))

theorem before (t u : Fin B) (k l : Fin K) (i j : Fin W) (v y : Fin P)
    (ne : (t,i) ≠ (u,j)) :
    number t k i v < number u l j y ↔
      t < u ∨ (t = u ∧ (k < l ∨ (k = l ∧ i < j))) := by
  unfold number
  simp only [pair_order, pair_eq, Fin.val_inj, ← Fin.lt_def]
  rcases (show t ≠ u ∨ i ≠ j from by
    by_cases h : t = u
    · exact Or.inr (fun eq => ne (Prod.ext h eq))
    · exact Or.inl h) with h|h
  · simp [h]
  · by_cases eq : t = u
    · subst u; by_cases same : k = l
      · subst l; simp [h]
      · simp [same]
    · simp [eq]

theorem different (t u : Fin B) (k l : Fin K) (i j : Fin W) (v y : Fin P)
    (ne : (t,i) ≠ (u,j)) : number t k i v ≠ number u l j y := by
  intro eq
  simp only [number,pair_eq,Fin.val_inj] at eq
  exact ne (Prod.ext eq.1.1.1 eq.1.2)

theorem low (t : Fin B) (k : Fin K) (i : Fin W) (v : Fin P) : number t k i v % P = v.val := by
  simp [number,pair,Nat.mod_eq_of_lt v.isLt]

theorem length (b l u : Nat) (fit : b+1 ≤ l) :
    let W := 2^(b+1)
    let T := 2^(l-(b+1))
    T * W = 2^l ∧ 2^u*(W*(2^(3*b)*T)) = 2^(l+3*b+u) := by
  dsimp
  rw [← Nat.pow_add,Nat.sub_add_cancel fit]
  refine ⟨rfl, ?_⟩
  simp only [← Nat.pow_add]
  congr 1
  omega

/-- A finite factor used to encode arbitrary payload arrays by distinct sorted
    lists, when the encoder itself is allowed to perform any computation. -/
def falling : Nat → Nat → Nat
  | _,0 => 1
  | a,b+1 => a*falling (a-1) b

theorem sixteen : falling 64 16 = 488526937079580 * falling 16 16 ∧
    2^48 < (488526937079580 : Nat) := by decide

#print axioms pair_order
#print axioms within_word
#print axioms before
#print axioms different
#print axioms low
#print axioms length
#print axioms sixteen
end Packed145
