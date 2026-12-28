import PromiseUse
import Shared.Complexity.Machines.PSPACE

/-!
# Note 160. A generator only promised on admissible calls

Use the original RAM and query encoding. The generator need only work on
positive widths and fitting initial arguments. The other four functions
are still required on every pair of state and data words at each width.
-/
noncomputable section
namespace SizeDepth.LegalCalls
open Complexity Shared

abbrev Q := Σ w : ℕ, Word w × Word w × Binary ℕ × Binary ℕ
abbrev Reply (w : ℕ) := Word w × Word w × Word w × Word w × Word w

def answers (R : RAM) (a : Q) : Reply a.1 :=
  let (s,d,n,k) := a.2
  (R.start a.1 n.val k.val, R.readAddress s, R.next s d, R.writeAddress s, R.writeData s)

abbrev Legal (w n k : ℕ) := 1 ≤ k ∧ k ≤ w ∧ n ≤ k * (2^w-1)
abbrev admissible (a : Q) := Legal a.1 a.2.2.2.1.val a.2.2.2.2.val

/-- A joint output on legal calls, in space polynomial in the width alone. -/
def OnLegal (R : RAM) : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), ∀ a : Q, admissible a →
    (∃ t, M.Outputs (encode a) (encode (answers R a)) t) ∧
    M.UsesSpace (encode a) ((a.1+1)^c)

theorem ceil_fit {w n k : ℕ} (pos : 0 < k) :
    (n+k-1)/k < 2^w ↔ n ≤ k * (2^w-1) := by
  rw [Nat.div_lt_iff_lt_mul pos]
  have mul : k * (2^w-1) + k = 2^w*k := by
    have step : ((2 : ℕ)^w - 1).succ = 2^w := by have := Nat.two_pow_pos w; omega
    rw [← Nat.mul_succ,step,Nat.mul_comm]
  omega

private theorem binary_size {z b : ℕ} (hb : 0 < b) (small : z < 2^b) :
    (enc (Binary.mk z)).size ≤ 4*b+1 := by
  have bits : z.log2 + 1 ≤ b := by
    by_cases e : z = 0
    · rw [e]; exact hb
    exact (Nat.log2_lt e).2 small
  let l := (List.range (z.log2+1)).map z.testBit
  have q := size_enc_list_le (l := l) (k := 3) (by intro a _; cases a <;> decide)
  change (enc l).size ≤ _
  have ll : l.length = z.log2+1 := by simp [l]
  omega

private theorem word_size {w : ℕ} (hw : 0 < w) (x : Word w) : (enc x).size ≤ 4*w+1 :=
  binary_size hw x.val.isLt

theorem query_bounds (a : Q) (ha : admissible a) :
    2*a.1+1 ≤ codeLength a ∧ codeLength a ≤ 22*a.1+9 := by
  rcases a with ⟨w,s,d,⟨n⟩,⟨k⟩⟩
  change Legal w n k at ha
  obtain ⟨pos,le,fit⟩ := ha
  have wp : 0 < w := by omega
  have ks : k < 2^w := lt_of_le_of_lt le Nat.lt_two_pow_self
  have ns : n < 2^(2*w) := by
    rw [two_mul,pow_add]
    exact lt_of_le_of_lt (fit.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      (Nat.mul_lt_mul_of_pos_right ks (Nat.two_pow_pos _))
  have a := word_size wp s
  have b := word_size wp d
  have c := binary_size (by omega : 0 < 2*w) ns
  have e := binary_size wp ks
  have len : codeLength (⟨w,s,d,⟨n⟩,⟨k⟩⟩ : Q) = (enc w).size +
      ((enc s).size + ((enc d).size +
      ((enc (Binary.mk n)).size + (enc (Binary.mk k)).size + 1) + 1) + 1) + 1 :=
    codeLength_eq _
  rw [size_enc_nat] at len
  change 2*w+1 ≤ codeLength (⟨w,s,d,⟨n⟩,⟨k⟩⟩ : Q) ∧ _ ≤ 22*w+9
  omega

theorem reply_bound {w : ℕ} (hw : 0 < w) (r : Reply w) : codeLength r ≤ 20*w+9 := by
  rcases r with ⟨a,b,c,d,e⟩
  have la := word_size hw a
  have lb := word_size hw b
  have lc := word_size hw c
  have ld := word_size hw d
  have le := word_size hw e
  have len : codeLength (a,b,c,d,e) =
      (enc a).size + ((enc b).size + ((enc c).size +
      ((enc d).size + (enc e).size + 1) + 1) + 1) + 1 := codeLength_eq _
  omega

theorem restrict (R : RAM) (h : R.IsUniform) : OnLegal R := by
  obtain ⟨M,c,hM⟩ := h
  refine ⟨M,6*c,fun a ha => ?_⟩
  have pos : 0 < a.1 := lt_of_lt_of_le ha.1 ha.2.1
  obtain ⟨halts,space⟩ := hM a
  refine ⟨halts,space.mono ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have factor := Nat.pow_le_pow_left (by omega : 2 ≤ a.1+1) 5
  have force : 32 * (a.1+1) ≤ (a.1+1)^5 * (a.1+1) := Nat.mul_le_mul_right (a.1+1) factor
  rw [pow_succ]
  have bound := (query_bounds a ha).2
  omega

/-- Missing calls at positive width use the valid pair (1,1).
    At zero width every output word is the unique zero. -/
def extend (R : RAM) : RAM :=
  { R with start := fun w n k => if Legal w n k then R.start w n k else R.start w 1 1 }

def defaultQ : Q := ⟨1,⟨0⟩,⟨0⟩,⟨1⟩,⟨1⟩⟩

def clean (a : Q) : Q :=
  if a.1 = 0 then defaultQ
  else if admissible a then a else ⟨a.1, a.2.1,a.2.2.1,⟨1⟩,⟨1⟩⟩

theorem admissible_clean (a : Q) : admissible (clean a) := by
  unfold clean
  split
  · decide
  · rename_i nonzero
    split
    · assumption
    · change Legal a.1 1 1
      have two := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a.1 by omega)
      refine ⟨le_rfl,by omega,?_⟩
      rw [one_mul]
      omega

theorem clean_ptime : PTime enc clean := by
  have width : PTime (enc : Q → Tree) fun a => a.1 := by ptime
  have n : BTime (enc : Q → Tree) fun a => a.2.2.2.1.val :=
    show PTime (enc : Q → Tree) fun a => a.2.2.2.1 by ptime
  have k : BTime (enc : Q → Tree) fun a => a.2.2.2.2.val :=
    show PTime (enc : Q → Tree) fun a => a.2.2.2.2 by ptime
  have ok : PDec enc admissible :=
    (PDec.leBinary (.const 1) k).and ((PDec.leBinary k width.btime).and
      (PDec.leBinary n (k.mulNat (((BTime.const 2).powNat width).subNat (.const 1)))))
  unfold clean
  refine PTime.ite (.eq width (.const 0)) (.const _) (PTime.ite ok .self ?_)
  have data : PTime (enc : Q → Tree) fun a =>
      (a.2.1,a.2.2.1,(Binary.mk 1 : Binary ℕ),(Binary.mk 1 : Binary ℕ)) := by ptime
  exact PTree.node width data

def zeroW : Word 0 := ⟨0⟩

def zeroReply : Reply 0 := (zeroW,zeroW,zeroW,zeroW,zeroW)

private theorem only_reply (r : Reply 0) : r = zeroReply := by
  have unique (v : Word 0) : v = zeroW := by
    apply Binary.ext
    exact (inferInstance : Subsingleton (Fin 1)).elim _ _
  rcases r with ⟨a,b,c,d,e⟩
  rw [unique a, unique b, unique c, unique d, unique e]
  rfl

theorem answers_extend (R : RAM) (a : Q) :
    encode (answers (extend R) a) =
    if a.1 = 0 then encode zeroReply else encode (answers R (clean a)) := by
  rcases a with ⟨w,s,d,⟨n⟩,⟨k⟩⟩
  by_cases z : w = 0
  · subst w
    rw [ite_eq_left (by rfl)]
    exact congrArg (fun r : Reply 0 => encode r) (only_reply _)
  let a : Q := ⟨w,s,d,⟨n⟩,⟨k⟩⟩
  let b : Q := ⟨w,s,d,⟨1⟩,⟨1⟩⟩
  have h : clean a = if Legal w n k then a else b := by
    unfold clean
    rw [ite_eq_right (show a.1 ≠ 0 from z)]
  rw [ite_eq_right (show a.1 ≠ 0 from z), h]
  change encode ((if Legal w n k then R.start w n k else R.start w 1 1), R.readAddress s,
    R.next s d, R.writeAddress s, R.writeData s) = _
  split
  · rename_i ok
    rw [ite_eq_left ok]; rfl
  · rename_i bad
    rw [ite_eq_right bad]; rfl

/-- The final step converts the encoded output calculation into the
    machine required by InPolySpace, as in SizeDepth.Sanity. -/
private theorem machine {R : RAM} (h : SpaceFun enc fun a => encode (answers R a)) :
    R.IsUniform := by
  have strings : SpaceFun (fun a : Q => enc (encode a)) fun a => encode (answers R a) :=
    h.pull id (PTime.of_encode (f := fun a : Q => a) PTree.self)
  obtain ⟨t, b, hb, ev⟩ := strings
  obtain ⟨M, c, -, space⟩ := t.exists_machine
  obtain ⟨k, le⟩ := (PBound.const c).mul (hb.pull (e' := (enc : Q → Tree)) id PTime.self.encode)
  exact ⟨M,k,fun a => (space _ _ _ (ev a)).imp_right (·.mono (by simpa only [codeLength_eq,id] using le a))⟩

theorem totalize (R : RAM) (h : OnLegal R) : (extend R).IsUniform := by
  obtain ⟨M,c,hM⟩ := h
  have width : PTime (enc : Q → Tree) fun a => (clean a).1 := clean_ptime.sigmaFst
  have raw : SpaceFun enc fun a => encode (answers R (clean a)) := by
    refine TuringMachine.spaceFun_of_outputs (M := M) clean_ptime.encode (width.succ.pbound.pow c) ?_
      (fun a => hM _ (admissible_clean a))
    refine (((PBound.const 20).mul width.pbound).add (.const 9)).of_le ?_
    intro a
    have ha := admissible_clean a
    exact reply_bound (lt_of_lt_of_le ha.1 ha.2.1) _
  have hw : PTime (enc : Q → Tree) fun a => a.1 := by ptime
  have corrected : SpaceFun enc fun a : Q =>
      if a.1 = 0 then encode zeroReply else encode (answers R (clean a)) :=
    SpaceFun.map raw (fun a bs => if a.1 = 0 then encode zeroReply else bs)
      (.ite (.eq hw.weaken (.const 0)) (.const _) .var)
  exact machine (corrected.congr (answers_extend R))

theorem extend_run {R : RAM} {w k : ℕ} {x : List Bool} (ok : Legal w x.length k) (t : ℕ) :
    (extend R).run w k x t = R.run w k x t := by
  induction t with
  | zero => simp only [RAM.run,extend,ite_eq_left ok]
  | succ t ih => rw [RAM.run, RAM.run, ih]; rfl

/-- Apply the existing sparse promise proof, keeping the original source
    processor on all runs in the conclusion. -/
theorem no_stable_legal {ε : ℝ} (pos : 0 < ε) (small : ε < 1/3) (R : RAM) (h : OnLegal R)
    (w k : ℕ → ℕ) (fits : RAM.InputFits w k) (short : ExponentAtMost w 0) (M C : ℕ) :
    ¬ ∀ x : List Bool, Strict.Audit.PaperInputs x → M ≤ x.length →
      ∀ t ≥ C * power (4/3-ε) x.length + C,
        ((R.run (w x.length) (k x.length) x t).1.val.val % 2 = 1 ↔ x ∈ QBF) := by
  intro good
  apply Strict.Audit.no_stable_ram pos small (extend R) (totalize R h) w k fits short M C
  intro x hx large t late
  rw [extend_run (x := x) (fits x.length)]
  exact good x hx large t late


/- On oversized inputs at w=k=1, the unobservable start field can
    contain any set. On every legal call the processor agrees with R. -/
open Classical in
def hide (R : RAM) (S : Set ℕ) : RAM :=
  { R with start := fun w n k =>
      if Legal w n k then R.start w n k else wordOf w (decide (n-2 ∈ S)).toNat }

theorem hide_legal (R : RAM) (hR : OnLegal R) (S : Set ℕ) : OnLegal (hide R S) := by
  obtain ⟨M,c,h⟩ := hR
  refine ⟨M,c,fun a ha => ?_⟩
  have eq : answers (hide R S) a = answers R a := by
    simp only [answers,hide,ite_eq_left ha]
  rw [eq]
  exact h a ha

theorem hidden_start (R : RAM) (S : Set ℕ) (n : ℕ) :
    ((hide R S).start 1 (n+2) 1).val.val = 1 ↔ n ∈ S := by
  classical
  have bad : ¬ Legal 1 (n+2) 1 := by simp [Legal]
  by_cases hn : n ∈ S <;> simp [hide,bad,val_wordOf,hn]

/-- OnLegal is strictly weaker for a given total record. -/
theorem strict : ∃ R : RAM, OnLegal R ∧ ¬ R.IsUniform := by
  classical
  have : Countable TuringMachine :=
    Function.Surjective.countable (f := TuringMachine.ofString) fun M =>
      let ⟨d,hd⟩ := M.exists_description
      ⟨d ++ [],hd []⟩
  obtain ⟨R,_,_,huniform,_⟩ := exists_ram_simulating []
  by_contra absent
  have all (S : Set ℕ) : (hide R S).IsUniform := by
    by_contra bad
    exact absent ⟨_,hide_legal R (restrict R huniform) S,bad⟩
  have run (S : Set ℕ) : ∃ M : TuringMachine, ∀ a : Q, ∃ t,
      M.Outputs (encode a) (encode (answers (hide R S) a)) t := by
    obtain ⟨M,c,hM⟩ := all S
    exact ⟨M,fun a => (hM a).1⟩
  choose prog eval using run
  have inj : Function.Injective prog := by
    intro S S' eq
    ext n
    let a : Q := ⟨1,⟨0⟩,⟨0⟩,⟨n+2⟩,⟨1⟩⟩
    obtain ⟨_,hs⟩ := eval S a
    obtain ⟨_,hs'⟩ := eval S' a
    rw [eq] at hs
    have h := congrArg (fun z : Reply a.1 => z.1.val.val) (encode_injective (hs.unique hs'))
    rw [← hidden_start R S n, ← hidden_start R S' n]
    exact iff_of_eq (congrArg (· = 1) h)
  have : Countable (Set ℕ) := inj.countable
  obtain ⟨f,onto⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f onto

#print axioms hide_legal
#print axioms hidden_start
#print axioms strict

#print axioms ceil_fit
#print axioms query_bounds
#print axioms reply_bound
#print axioms restrict
#print axioms admissible_clean
#print axioms clean_ptime
#print axioms answers_extend
#print axioms totalize
#print axioms extend_run
#print axioms no_stable_legal
end SizeDepth.LegalCalls
