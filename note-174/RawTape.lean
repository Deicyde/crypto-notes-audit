import TuringMachine
import ProofSearch174

/-! Note 174. A lower bound for every reducing machine on unnormalized inputs.
We require only the output-length part of Theorem 11.7, on positive clauses. -/
namespace RawTape
open Complexity ProofSystems Note174

variable (M : TuringMachine)

theorem advance (h : Nat) (m : Move) : ((h : Int) + m.offset).toNat ≤ h+1 := by
  cases m <;> simp only [Move.offset] <;> omega

theorem bounds (x : List Bool) (t : Nat) :
    (M.run x t).inputHead ≤ t + 1 ∧ (M.run x t).output.length ≤ t := by
  induction t with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ t ih =>
    simp only [TuringMachine.run, TuringMachine.step]
    split
    · omega
    · constructor
      · exact Nat.le_trans (Nat.min_le_left ..)
          (Nat.le_trans (advance _ _) (Nat.succ_le_succ ih.1))
      · simp only [List.length_append]
        have one (p : Option Bool) : p.toList.length ≤ 1 := by cases p <;> simp
        exact Nat.add_le_add ih.2 (one _)

theorem common (p a b : List Bool) (t : Nat) (ht : t ≤ p.length) :
    M.run (p ++ a) t = M.run (p ++ b) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [TuringMachine.run, ih (by omega)]
    let c := M.run (p ++ b) t
    have near : c.inputHead ≤ p.length := Nat.le_trans (bounds M (p ++ b) t).1 ht
    have cell : TuringMachine.inputCell (p ++ a) c.inputHead =
        TuringMachine.inputCell (p ++ b) c.inputHead := by
      cases h : c.inputHead with
      | zero => rfl
      | succ i =>
        have hi : i < p.length := by omega
        simp only [TuringMachine.inputCell, List.getElem?_append_left hi]
    have room (m : Move) (z : List Bool) :
        min ((c.inputHead : Int) + m.offset).toNat ((p ++ z).length + 1) =
          ((c.inputHead : Int) + m.offset).toNat := by
      have := advance c.inputHead m
      rw [List.length_append]
      exact Nat.min_eq_left (by omega)
    change M.step (p ++ a) c = M.step (p ++ b) c
    simp only [TuringMachine.step, cell, room]

theorem frozen (x : List Bool) (t k : Nat) (h : (M.run x t).state = none) :
    M.run x (t + k) = M.run x t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, TuringMachine.run, ih, TuringMachine.step, h]

theorem same_final (x : List Bool) (t u : Nat) (h : (M.run x t).state = none)
    (g : (M.run x u).state = none) : M.run x t = M.run x u := by
  rw [← frozen M x t u h, Nat.add_comm t u, frozen M x u t g]

def clause (k : Nat) : Clause Nat := [(k,true), (0,true), (1,true)]

def many (k : Nat) : Nat → CNF Nat
  | 0 => []
  | n+1 => clause k :: many (k+1) n

def Clean (F : CNF Nat) : Prop :=
  F.Satisfiable ∧ F.Nodup ∧
  ∀ C ∈ F, C.length = 3 ∧ (C.map Prod.fst).Nodup ∧ ∀ l ∈ C, l.2 = true

theorem many_spec (k n : Nat) (hk : 1 < k) :
    (many k n).size = 3*n ∧ Clean (many k n) ∧
    ∀ C ∈ many k n, ∃ j ≥ k, C = clause j := by
  induction n generalizing k with
  | zero =>
    refine ⟨rfl, ⟨⟨fun _ => true, ?_⟩, .nil, ?_⟩, ?_⟩ <;> simp [many,CNF.Holds]
  | succ n ih =>
    obtain ⟨size, ⟨_, nd, pcs⟩, form⟩ := ih (k+1) (by omega)
    have form' : ∀ C ∈ many k (n+1), ∃ j ≥ k, C = clause j := by
      intro C mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨k, Nat.le_refl _, rfl⟩
      · obtain ⟨j,hj,rfl⟩ := form _ mem
        exact ⟨j, by omega, rfl⟩
    refine ⟨?_, ⟨⟨fun _ => true, ?_⟩, List.nodup_cons.mpr ⟨?_,nd⟩, ?_⟩, form'⟩
    · simp only [many, CNF.size, List.map_cons, List.sum_cons] at size ⊢
      change 3 + _ = _
      omega
    · intro C mem
      obtain ⟨j, _, rfl⟩ := form' _ mem
      exact ⟨(j,true), List.mem_cons_self, rfl⟩
    · intro mem
      obtain ⟨j, hj, eq⟩ := form _ mem
      simp only [clause, List.cons.injEq, Prod.mk.injEq] at eq
      omega
    · intro C mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [clause, show k ≠ 0 by omega, show k ≠ 1 by omega]
      · exact pcs _ mem

def tape (name : Nat → Tree) (F : CNF Nat) : List Bool :=
  (Tree.ofList (F.map (encodeClause name))).word

def leader (name : Nat → Tree) (k : Nat) : List Bool :=
  true :: (encodeClause name (clause k)).word

theorem first (name : Nat → Tree) (k n : Nat) :
    tape name (many k (n+1)) = leader name k ++ tape name (many (k+1) n) := rfl

theorem long_first (name : Nat → Tree) (k : Nat) :
    (name k).word.length ≤ (leader name k).length := by
  simp only [leader, clause, encodeClause, List.map_cons, Tree.ofList, Tree.word,
    List.length_cons, List.length_append]
  omega

def unary (k : Nat) : Tree := .ofList (List.replicate k .nil)
def LongNames (name : Nat → Tree) : Prop :=
  ∀ t : Nat, ∃ k > 1, t ≤ (name k).word.length

theorem list_floor (xs : List Tree) : xs.length < (Tree.ofList xs).word.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [Tree.ofList, Tree.word, List.length_cons, List.length_append]
    omega

theorem unbounded_unary : LongNames unary := by
  intro t
  refine ⟨t+2, by omega, ?_⟩
  have large := list_floor (List.replicate (t+2) Tree.nil)
  rw [List.length_replicate] at large
  unfold unary
  omega

theorem unbounded_binary : LongNames encodedBinary := by
  intro t
  refine ⟨2^(t+1), Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self, ?_⟩
  have large := list_floor (((List.range ((2^(t+1)).log2+1)).map (2^(t+1)).testBit).map Tree.ofBool)
  rw [List.length_map,List.length_map,List.length_range,Nat.log2_two_pow] at large
  rw [encodedBinary, Nat.log2_two_pow]
  omega

/-- Only the minimum output size is required. No truth condition or proof
size gap is imposed. The machine may use any finite budget per literal count,
even a noncomputable, nonmonotone budget, and ignore all small inputs. -/
def Works (name : Nat → Tree) (budget : Nat → Nat) (cut : Nat) : Prop :=
  ∀ F : CNF Nat, Clean F → cut ≤ F.size →
    ∃ y, F.size ≤ y.length ∧ M.Outputs (tape name F) y (budget F.size)

theorem no_budget (name : Nat → Tree) (long : LongNames name) (budget : Nat → Nat)
    (cut : Nat) : ¬Works M name budget cut := by
  intro h
  let t := budget (3*(cut+1))
  obtain ⟨k,hk,big⟩ := long t
  obtain ⟨ss,cs,_⟩ := many_spec k (cut+1) hk
  obtain ⟨sl,cl,_⟩ := many_spec k (cut+t+1) hk
  obtain ⟨_,_,out⟩ := h _ cs (by omega)
  rw [ss,first] at out
  have agree := common M (leader name k) (tape name (many (k+1) cut))
    (tape name (many (k+1) (cut+t))) t (Nat.le_trans big (long_first _ _))
  have early := out.1
  change (M.run _ t).state = none at early
  rw [agree] at early
  obtain ⟨y, len, later⟩ := h _ cl (by omega)
  rw [first] at later
  have eq := same_final M _ _ _ early later.1
  have upper := (bounds M (leader name k ++ tape name (many (k+1) (cut+t))) t).2
  rw [eq,later.2] at upper
  omega

theorem both_encodings (budget : Nat → Nat) (cut : Nat) :
    ¬Works M unary budget cut ∧ ¬Works M encodedBinary budget cut :=
  ⟨no_budget M unary unbounded_unary budget cut, no_budget M encodedBinary unbounded_binary budget cut⟩

/-- Apply the machine obstruction to any putative raw-input map with the
length floor from ProofSearch. The output may use any tree name encoding. -/
theorem reduction_impossible (name out : Nat → Tree) (long : LongNames name)
    (budget : Nat → Nat) (cut : Nat) (f : CNF Nat → CNF Nat)
    (floor : ∀ F, F.WidthAtMost 3 → F.size ≤ (f F).size) :
    ¬∀ F : CNF Nat, F.WidthAtMost 3 → cut ≤ F.size →
      M.Outputs (tape name F) (tape out (f F)) (budget F.size) := by
  intro computes
  refine no_budget M name long budget cut ?_
  intro F clean big
  have w : F.WidthAtMost 3 := fun C mem => Nat.le_of_eq (clean.2.2 C mem).1
  exact ⟨_, Nat.le_trans (floor F w) (output_bit_floor out (f F)), computes F w big⟩

#print axioms common
#print axioms many_spec
#print axioms both_encodings
#print axioms reduction_impossible
end RawTape
