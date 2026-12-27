import Std

/-! Local encoders that send every block input to a list of distinct numbers.
  Only homogeneous backgrounds with one exceptional record are needed. -/
namespace Packed145
variable {B W K P R : Nat}

abbrev Slot (B W : Nat) := Fin B × Fin W
abbrev Entry (K P : Nat) := Fin K × Fin P
abbrev Code (B W K P R : Nat) := Slot B W → Entry K P → Fin R
abbrev Readout (B W P R : Nat) := (Slot B W → Fin R) → Fin B → Nat → Fin P

/-- Rank of the exceptional record against a constant background, counting from zero. -/
def rank (i : Fin W) (k d : Fin K) :=
  if k < d then 0 else if k = d then i.val else W-1

def sample (c : Code B W K P R) (i : Slot B W) (a d : Entry K P) :=
  fun j => c j (if j = i then a else d)

/-- Necessary tests for the claimed reduction. D can incorporate the sorter
    and an arbitrary decoder. It gets no separate access to the original data. -/
structure Works (c : Code B W K P R) (D : Readout B W P R) : Prop where
  distinct : ∀ (x : Slot B W → Entry K P) (i j : Slot B W),
    c i (x i) = c j (x j) → i = j
  single : ∀ i a d r, r < W → D (sample c i a d) i.1 r =
    if r = rank i.2 a.1 d.1 then a.2 else d.2

variable {c : Code B W K P R} {D : Readout B W P R}

theorem same_readout (h : Works c D) (i : Slot B W) (a b : Entry K P)
    (eq : c i a = c i b) (d : Entry K P) (j : Nat) (small : j < W) :
    (if j = rank i.2 a.1 d.1 then a.2 else d.2) =
    (if j = rank i.2 b.1 d.1 then b.2 else d.2) := by
  have same : sample c i a d = sample c i b d := by
    funext r
    by_cases hr : r = i
    · subst r; simp [sample,eq]
    · simp [sample,hr]
  rw [← h.single _ _ _ _ small, ← h.single i b d _ small, same]

theorem rank_lt (i : Fin W) (k d : Fin K) : rank i k d < W := by
  have := i.isLt; unfold rank; split <;> (try split) <;> omega

theorem no_increase (h : Works c D) (w : 2 ≤ W) (p : 2 ≤ P)
    (i : Slot B W) (a b : Entry K P) (eq : c i a = c i b) (lt : a.1 < b.1) : False := by
  obtain ⟨v,diff⟩ : ∃ v : Fin P, a.2 ≠ v := by
    by_cases z : a.2.val = 0
    · exact ⟨⟨1,by omega⟩, fun h => by have e : a.2.val = 1 := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0,by omega⟩, fun h => z (congrArg Fin.val h)⟩
  have same (d : Fin K) : rank i.2 a.1 d = rank i.2 b.1 d := by
    have val := same_readout h i a b eq (d,v) _ (rank_lt i.2 a.1 d)
    apply Classical.byContradiction; intro neq
    simp [neq, diff] at val
  have one := same a.1
  have two := same b.1
  simp [rank, lt, (Fin.ne_of_lt lt).symm, show ¬ b.1 < a.1 by omega] at one two
  omega

theorem tagged (h : Works c D) (w : 2 ≤ W) (p : 2 ≤ P)
    (i j : Slot B W) (a b : Entry K P) (eq : c i a = c j b) : i = j ∧ a = b := by
  have ij : i = j := by
    apply Classical.byContradiction; intro ne
    exact ne (h.distinct (fun r => if r = i then a else b) i j (by simpa [Ne.symm ne] using eq))
  subst j
  have payload := same_readout h i a b eq b _ (rank_lt i.2 a.1 b.1)
  simp at payload
  have k₁ : ¬ a.1 < b.1 := no_increase h w p i a b eq
  have k₂ : ¬ b.1 < a.1 := no_increase h w p i b a eq.symm
  exact ⟨rfl,Prod.ext (by omega) payload⟩

/-- Elementary finite counting, using only the standard library. -/
theorem count {u v : Nat} (f : Fin u → Fin v)
    (inj : ∀ i j, f i = f j → i = j) : u ≤ v := by
  induction u generalizing v with
  | zero => omega
  | succ u ih =>
    let last : Fin (u+1) := ⟨u,by omega⟩
    let z := (f last).val
    have ne (i : Fin u) : (f i.castSucc).val ≠ z := by
      intro eq
      have := congrArg Fin.val (inj _ _ (show f i.castSucc = f last from Fin.ext eq))
      simp [last] at this
      omega
    have vz : z < v := (f last).isLt
    let g (i : Fin u) : Fin (v-1) :=
      ⟨if (f i.castSucc).val < z then (f i.castSucc).val else (f i.castSucc).val-1,
       by have := ne i; split <;> omega⟩
    have small : u ≤ v-1 := by
      refine ih g ?_
      intro i j same
      have eq := congrArg Fin.val same
      have hi := ne i
      have hj := ne j
      simp only [g] at eq
      apply Fin.ext
      have hit : f i.castSucc = f j.castSucc := Fin.ext (by split at eq <;> split at eq <;> omega)
      exact congrArg (fun q : Fin (u+1) => q.val) (inj _ _ hit)
    omega

def unpair {u v : Nat} (x : Fin (u*v)) : Fin u × Fin v :=
  have pos : 0 < u := by
    by_cases h : u = 0
    · have lt := x.isLt; simp [h] at lt
    · omega
  (⟨x.val % u,Nat.mod_lt _ pos⟩, ⟨x.val / u,Nat.div_lt_of_lt_mul x.isLt⟩)

theorem unpair_inj {u v : Nat} {x y : Fin (u*v)} (eq : unpair x = unpair y) : x = y := by
  have a : x.val % u = y.val % u := congrArg (fun z => z.1.val) eq
  have b : x.val / u = y.val / u := congrArg (fun z => z.2.val) eq
  apply Fin.ext
  exact (Nat.div_add_mod x.val u).symm.trans (by rw [a,b,Nat.div_add_mod])

theorem slots (h : Works c D) (w : 2 ≤ W) (p : 2 ≤ P) : (B*W)*(K*P) ≤ R := by
  refine count (fun i => c (unpair (unpair i).1) (unpair (unpair i).2)) ?_
  intro i j eq
  obtain ⟨left,right⟩ := tagged h w p _ _ _ _ eq
  exact unpair_inj (Prod.ext (unpair_inj left) (unpair_inj right))

theorem width {l b u k : Nat} {code : Code B W (2^b) (2^u) (2^k)}
    {readout : Readout B W (2^u) (2^k)}
    (h : Works code readout) (w : 2 ≤ W) (p : 2 ≤ 2^u) (n : B*W = 2^l) :
    l+b+u ≤ k := by
  have size := slots h w p
  rw [n, ← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc] at size
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp size

#print axioms same_readout
#print axioms no_increase
#print axioms tagged
#print axioms count
#print axioms slots
#print axioms width
end Packed145
