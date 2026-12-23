import RamLinearTime.Statements
import ThirdCell

/-! A nonconstant example for the in-memory statement. -/
namespace RamLinearTime.FirstCell

open InMemory

def test : Program := [.load 4 5, .branchIfEq 4 5 3, .reject, .accept]
def machine (factor : ℕ) : Machine := ⟨test, factor⟩
def result (x : Input) : Instr := if x.entries.getD 0 0 = 0 then .accept else .reject

theorem det (f : ℕ) : ∀ r, .guess r ∉ (machine f).program := by simp [machine,test]

theorem both_outcomes :
    result ⟨[0,0],by decide,by simp⟩ = .accept ∧ result ⟨[1,0],by decide,by simp⟩ = .reject := ⟨rfl,rfl⟩

def step {w : ℕ} (c : Config w) : Config w := (test.fetch c).exec c

theorem classify {w : ℕ} (x : Input) (c : Config w)
    (pc : c.pc = 0) (reg : c.reg 5 = 0) (mem : (c.mem 0).toNat = x.entries.getD 0 0) :
    test.fetch (step (step c)) = result x := by
  have load : test.fetch c = .load 4 5 := by unfold Program.fetch; rw [pc]; rfl
  have pc1 : (step c).pc = 1 := by rw [step, load]; exact congrArg Nat.succ pc
  have zero : (step c).reg 5 = 0 := by
    rw [step, load]
    simp [Instr.exec, Config.assign, reg]
  have value : (step c).reg 4 = c.mem 0 := by
    rw [step, load]
    simp [Instr.exec, Config.assign, reg]
  have jump : test.fetch (step c) = .branchIfEq 4 5 3 := by
    unfold Program.fetch
    rw [pc1]
    rfl
  have decision : c.mem 0 = 0 ↔ x.entries.getD 0 0 = 0 := by
    rw [BitVec.toNat_eq, mem]
    rfl
  have last : (step (step c)).pc = if x.entries.getD 0 0 = 0 then 3 else 2 := by
    rw [step, jump]
    simp only [Instr.exec, value, zero, decision, pc1]
  unfold Program.fetch result
  rw [last]
  split <;> rfl

theorem halts {w : ℕ} (x : Input) (c : Config w) (h : test.fetch c = result x) :
    step c = c := by
  rw [step, h]
  unfold result
  split <;> rfl

theorem stable {w : ℕ} (x : Input) (cfg : ℕ → Config w) (run : ∀ k, cfg (k+1) = step (cfg k))
    (pc : (cfg 0).pc = 0) (reg : (cfg 0).reg 5 = 0)
    (mem : ((cfg 0).mem 0).toNat = x.entries.getD 0 0)
    (t : ℕ) (late : 2 ≤ t) : test.fetch (cfg t) = result x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' late
  clear late
  induction k with
  | zero =>
    rw [show 0+2 = (0+1)+1 by rfl, run, run]
    exact classify x _ pc reg mem
  | succ k ih =>
    rw [Nat.succ_add, run, halts x _ ih, ih]

theorem cap (f : ℕ) (x : Input) :
    x.entries.getD 0 0 < 2 ^ ((f+1)*(x.length.log2+1)) := by
  have pos : 0 < x.entries.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) x.two_le
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem pos]
  have enough : x.length < 2 ^ ((f+1)*(x.length.log2+1)) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ f.succ_pos))
  exact Nat.lt_trans (x.small _ (List.getElem_mem pos)) enough

theorem source_result (x : Input) (t : ℕ) (ht : x.length ≤ t) : (machine 0).after x [] t = result x := by
  apply stable x (test.run ((0+1)*(x.length.log2+1)) x []) (fun _ => rfl) rfl rfl _ t (Nat.le_trans x.two_le ht)
  exact Nat.mod_eq_of_lt (cap 0 x)

theorem verifier_result (f : ℕ) (x : Input) (t u : ℕ) (y : List ℕ) (s : ℕ) (late : 2 ≤ s) :
    test.fetch (test.runOn ((f+1)*(x.length.log2+1)) x [t,u] y s) = result x := by
  let cfg := test.runOn ((f+1)*(x.length.log2+1)) x [t,u] y
  have follows (k : ℕ) : cfg (k+1) = step (cfg k) := Function.iterate_succ_apply' _ _ _
  refine stable x cfg follows rfl rfl ?_ s late
  have pos : 0 < x.entries.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) x.two_le
  change (BitVec.ofNat _ ((x.entries ++ y).getD 0 0)).toNat = x.entries.getD 0 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left pos, ← List.getD_eq_getElem?_getD]
  exact Nat.mod_eq_of_lt (cap f x)

def Body (M V : Machine) (K : ℕ) (x : Input) (t m : ℕ) : Prop :=
      let w := (V.factor + 1) * (x.length.log2 + 1)
      let after (y : List ℕ) (u : ℕ) := V.program.fetch (V.program.runOn w x [t, u] y (K * m))
      (∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u ∈ [.accept, .reject]) ∧
      (M.after x [] t = .accept ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u = .accept)

theorem verifies (f : ℕ) (x : Input) (t m : ℕ) (ht : x.length ≤ t) (hm : 1 ≤ m) :
    Body (machine 0) (machine f) 2 x t m := by
  have answer (u y) := verifier_result f x t u y (2*m) (by omega)
  constructor
  · intro y _ u _
    change test.fetch (test.runOn ((f+1)*(x.length.log2+1)) x [t,u] y (2*m)) ∈ [.accept,.reject]
    rw [answer u y]
    unfold result
    split <;> simp
  · rw [source_result x t ht]
    constructor
    · intro yes
      refine ⟨List.replicate m 0, ⟨List.length_replicate, ?_⟩, ?_⟩
      · intro a h
        rw [(List.mem_replicate.mp h).2]
        exact Nat.two_pow_pos _
      · exact fun u _ => (answer u _).trans yes
    · rintro ⟨y, _, allPass⟩
      exact (answer 0 y).symm.trans (allPass 0 (Nat.two_pow_pos _))

#print axioms verifies
#print axioms both_outcomes

def Width (V : Machine) (x : Input) := (V.factor + 1) * (x.length.log2 + 1)

def Witness (M V : Machine) (d C K : ℕ) : Prop :=
  (∀ r, .guess r ∉ V.program) ∧ ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d →
    Body M V K x t (certificateLength C t)

def Fitted (M V : Machine) (d C K : ℕ) : Prop :=
  0 < C ∧ 0 < K ∧ (∀ r, .guess r ∉ V.program) ∧
  ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d →
    (x.length + certificateLength C t + 3 < 2 ^ Width V x ∧ t < 2 ^ Width V x) ∧
    Body M V K x t (certificateLength C t)

def TimeFitsAtPowers (V : Machine) (d : ℕ) : Prop :=
  ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d → (∃ j : ℕ, t = 2^j) →
    t < 2 ^ Width V x

theorem upstream_iff : InMemorySpeedup ↔
    ∀ (M : Machine) (d : ℕ), (∀ r, .guess r ∉ M.program) → ∃ (V : Machine) (C K : ℕ), Witness M V d C K :=
  Iff.rfl

theorem powers_of_fitted {M V : Machine} {d C K : ℕ} (h : Fitted M V d C K) : TimeFitsAtPowers V d :=
  fun x t lo hi _ => (h.2.2.2 x t lo hi).1.2

theorem verifier_works (d f : ℕ) : Witness (machine 0) (machine f) d 1 2 := by
  refine ⟨det f, ?_⟩
  intro x t lo _
  have two : 2 ≤ t := Nat.le_trans x.two_le lo
  apply verifies f x t _ lo
  have h0 := (certificateLength_le_iff (C := 1) (m := 0) two)
  rw [Nat.zero_mul, Nat.one_mul] at h0
  omega

theorem width_eq (f : ℕ) (x : Input) :
    (ThirdCell.verifier f).wordLength x.entries = (f+1) * (x.length.log2 + 1) := by
  rw [Complexity.WordRAM.Machine.wordLength, x.scale_eq]
  rfl

theorem fitted_verifier_works {d : ℕ} (hd : 3 ≤ d) : Fitted (machine 0) (machine (d-1)) d 1 2 := by
  refine ⟨by decide, by decide, det _, ?_⟩
  intro x t lo hi
  have two : 2 ≤ t := Nat.le_trans x.two_le lo
  have bound := certificateLength_le (C := 1) two
  rw [Nat.one_mul] at bound
  have room := ThirdCell.full_size x hd hi bound
  rw [width_eq] at room
  exact ⟨room, (verifier_works d (d-1)).2 x t lo hi⟩

theorem fit_lower {d : ℕ} (hd : 3 ≤ d) (V : Machine) (h : TimeFitsAtPowers V d) :
    d ≤ V.factor + 1 := by
  apply ThirdCell.fit_lower hd (ThirdCell.verifier V.factor)
  intro x t lo hi power
  rw [width_eq]
  exact h x t lo hi power

/-- The smaller model-independent lower bound on the repaired width
already follows from preserving t for every power-of-two test. -/
theorem sharp (d : ℕ) (hd : 3 ≤ d) :
    (∀ r, .guess r ∉ (machine 0).program) ∧
    (∃ V : Machine, V.factor+1 = 1 ∧ Witness (machine 0) V d 1 2) ∧
    (∀ V : Machine, 1 ≤ V.factor+1) ∧
    (∃ V : Machine, V.factor+1 = d ∧ Fitted (machine 0) V d 1 2) ∧
    (∀ V : Machine, TimeFitsAtPowers V d → d ≤ V.factor+1) :=
  ⟨det 0, ⟨machine 0, rfl, verifier_works d 0⟩, fun V => Nat.succ_pos _,
   ⟨machine (d-1), Nat.sub_add_cancel (by omega), fitted_verifier_works hd⟩, fit_lower hd⟩

#print axioms upstream_iff
#print axioms sharp

end RamLinearTime.FirstCell
