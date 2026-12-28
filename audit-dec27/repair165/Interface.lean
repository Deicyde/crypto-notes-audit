import Words
namespace Widen
variable {w W : Nat}

def cut (w : Nat) (ys : List Nat) := ys.map (· % 2^w)
def legal (w m : Nat) (ys : List Nat) := ys.length = m ∧ ∀ a ∈ ys, a < 2^w

theorem cut_legal {m : Nat} {ys : List Nat} (len : ys.length = m) :
    legal w m (cut w ys) := by
  refine ⟨by simp [cut,len], ?_⟩
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem lift_legal (h : w ≤ W) {m : Nat} {ys : List Nat} (ok : legal w m ys) :
    legal W m ys ∧ cut w ys = ys := by
  refine ⟨⟨ok.1, fun a ha => Nat.lt_of_lt_of_le (ok.2 a ha)
    (Nat.pow_le_pow_right (by decide) h)⟩, ?_⟩
  calc cut w ys = ys.map id := List.map_congr_left fun a ha => Nat.mod_eq_of_lt (ok.2 a ha)
       _ = ys := List.map_id _

/-- Surjectivity in the order certificate first, then universal test. -/
theorem certificate_transfer (h : w ≤ W) (m : Nat)
    (P : List Nat → Nat → Prop) :
    (∃ ys, legal w m ys ∧ ∀ u < 2^w, P ys u) ↔
    (∃ ys, legal W m ys ∧ ∀ u < 2^W, P (cut w ys) (u % 2^w)) := by
  constructor
  · rintro ⟨ys, len, pass⟩
    obtain ⟨big, same⟩ := lift_legal h len
    refine ⟨ys, big, fun u _ => ?_⟩
    rw [same]
    exact pass _ (Nat.mod_lt _ (Nat.two_pow_pos _))
  · rintro ⟨ys, len, pass⟩
    refine ⟨cut w ys, cut_legal len.1, fun u small => ?_⟩
    have a := pass u (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) h))
    rwa [Nat.mod_eq_of_lt small] at a

def ArrayOK (w : Nat) (xs big : List Nat) : Prop :=
  xs.length = big.length ∧ ∀ i, BitVec.ofNat w (big.getD i 0) = BitVec.ofNat w (xs.getD i 0)

theorem append_cut (w : Nat) (xs ys : List Nat) :
    ArrayOK w (xs ++ cut w ys) (xs ++ ys) := by
  constructor
  · simp [cut]
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i < xs.length
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  have ge := Nat.le_of_not_lt h
  rw [List.getElem?_append_right ge, List.getElem?_append_right ge, cut, List.getElem?_map]
  cases ys[i-xs.length]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.getD_some, BitVec.toNat_eq,
      BitVec.toNat_ofNat, Nat.mod_mod]

theorem library_layout (w : Nat) (n t u : Nat) (x y : List Nat) :
    ArrayOK w ([n,t] ++ x ++ cut w y ++ [u % 2^w]) ([n,t] ++ x ++ y ++ [u]) := by
  simpa only [cut, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    using append_cut w ([n,t] ++ x) (y ++ [u])

theorem initial_memory (h : w ≤ W) (x y : List Nat) :
    MemOK (fun i : BitVec w => BitVec.ofNat w ((x ++ cut w y).getD i.toNat 0))
      (fun i : BitVec W => BitVec.ofNat W ((x ++ y).getD i.toNat 0)) := by
  intro i
  simpa only [BitVec.toNat_setWidth_of_le h, BitVec.setWidth_ofNat_of_le h]
    using (append_cut w x y).2 i.toNat

/-- The wider multiplier depends only on the old multiplier, exponent and certificate constant. -/
theorem room {c d C n t m l : Nat} (two : 2 ≤ n) (len : n < 2^l)
    (small : n ≤ t) (large : t ≤ n^d) (cert : m ≤ C*t) :
    c*l < (c+d+C+4)*l ∧ n+t+m+3 < 2^((c+d+C+4)*l) := by
  have lp : 0 < l := by
    by_cases z : l = 0
    · simp [z] at len; omega
    · omega
  have a : C+4 ≤ (c+C+4)*l :=
    Nat.le_trans (by omega : C+4 ≤ c+C+4) (Nat.le_mul_of_pos_right _ lp)
  have b := Nat.le_mul_of_pos_right (d+C+4) lp
  have low : c*l < (c+d+C+4)*l := by
    rw [show c+d+C+4 = c+(d+C+4) by omega, Nat.add_mul]
    omega
  refine ⟨low, ?_⟩
  have upper : t ≤ 2^(d*l) := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.le_trans large (Nat.pow_le_pow_left (Nat.le_of_lt len) d)
  have overhead : C+4 ≤ 2^((c+C+4)*l) :=
    Nat.le_trans a (Nat.le_of_lt Nat.lt_two_pow_self)
  have product := Nat.mul_le_mul overhead upper
  rw [← Nat.pow_add, ← Nat.add_mul, show c+C+4+d = c+d+C+4 by omega, Nat.add_mul C] at product
  omega

theorem budget {m l : Nat} (lp : 0 < l) (bound : l ≤ 4*m) (K : Nat) :
    3*l+7+2*(K*m)+1 ≤ (2*K+21)*m ∧
    4*l+4+2*(K*m)+1 ≤ (2*K+21)*m := by
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem mask_formula (h : w < W) :
    ((1 : BitVec W) <<< (BitVec.ofNat W w).toNat) - 1 = mask w W := by
  have ok : w < 2^W := Nat.lt_trans h Nat.lt_two_pow_self
  have lo : 1 < 2^W := Nat.lt_of_lt_of_le (by decide : 1 < 2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have v : 2^w < 2^W := Nat.pow_lt_pow_right (by decide) h
  have a : ((1 : BitVec W) <<< (BitVec.ofNat W w).toNat) = BitVec.ofNat W (2^w) := by
    rw [BitVec.toNat_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ok,
      Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    change (1 % 2^W * 2^w) % 2^W = _
    rw [Nat.mod_eq_of_lt lo, Nat.one_mul]
  rw [a, show (1 : BitVec W) = BitVec.ofNat W 1 by rfl,
    BitVec.ofNat_sub_ofNat_of_le _ _ lo (Nat.two_pow_pos _), mask, BitVec.toNat_eq,
    BitVec.toNat_setWidth_of_le (Nat.le_of_lt h), BitVec.toNat_allOnes,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

#print axioms certificate_transfer
#print axioms library_layout
#print axioms initial_memory
#print axioms room
#print axioms budget
#print axioms mask_formula
end Widen
