import DenseCNF.ProofSearch.Writing
import Shared.Complexity.PolyTime.Bridge

/-!
# An input-only obstruction for proof search

The short refutations below have a constant number of bits, independent of
the long, irrelevant name at the start of each input. The two inputs need
different refutations. The obstruction therefore persists if a machine is
given time for every bit of the shortest proof but only the literal count
of its input. This is a change to the input cost in note 174.
-/

noncomputable section
namespace DenseCNF.Search.ReadCost
open Complexity ProofSystems

section Machine
variable (M : TuringMachine)

private theorem advance (h : ℕ) (m : Move) : ((h : Int) + m.offset).toNat ≤ h+1 := by
  cases m <;> simp only [Move.offset] <;> omega

private theorem near (x : List Bool) (t : ℕ) : (M.run x t).inputHead ≤ t + 1 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [TuringMachine.run,TuringMachine.step]
    split
    · omega
    · exact (Nat.min_le_left ..).trans ((advance _ _).trans (Nat.succ_le_succ ih))

/-- The tape head has not seen a differing bit. -/
theorem same_run (p a b : List Bool) (t : ℕ) (ht : t ≤ p.length) :
    M.run (p ++ a) t = M.run (p ++ b) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [TuringMachine.run,ih (by omega)]
    let c := M.run (p ++ b) t
    have h : c.inputHead ≤ p.length := (near M (p ++ b) t).trans ht
    have cell : TuringMachine.inputCell (p ++ a) c.inputHead =
        TuringMachine.inputCell (p ++ b) c.inputHead := by
      cases e : c.inputHead with
      | zero => rfl
      | succ i =>
        have hi : i < p.length := by omega
        simp only [TuringMachine.inputCell,List.getElem?_append_left hi]
    have room (m : Move) (z : List Bool) :
        min ((c.inputHead : Int) + m.offset).toNat ((p ++ z).length + 1) =
          ((c.inputHead : Int) + m.offset).toNat := by
      have := advance c.inputHead m
      rw [List.length_append]
      exact Nat.min_eq_left (by omega)
    change M.step (p ++ a) c = M.step (p ++ b) c
    simp only [TuringMachine.step,cell,room]
end Machine

section Intersection
variable {V : Type} {Φ Ψ lines : List (LinearClause V)}

/-- If one list of parity clauses is a proof from both inputs, it is a
proof from the axioms they share, even if the two derivations used different
premises. For each non-shared line, one of the two derivations must justify
it by semantic implication. -/
theorem common_derivation {Δ : List (LinearClause V)}
    (both : ∀ C ∈ Φ, C ∈ Ψ → C ∈ Δ)
    (first : Derivation (ParityResolution.Infers Φ) lines)
    (second : Derivation (ParityResolution.Infers Ψ) lines) :
    Derivation (ParityResolution.Infers Δ) lines := by
  induction first with
  | nil => exact .nil
  | cons _ rule used ih =>
    cases second with
    | cons earlier other used' =>
      have tail := ih earlier
      cases rule with
      | implied h => exact tail.cons (.implied h) used
      | clause ax =>
        cases other with
        | implied h => exact tail.cons (.implied h) used'
        | clause ax' => exact tail.cons (.clause (both _ ax ax')) (by simp)

theorem incompatible (x : V → Bool) (holds : ∀ C ∈ Φ, C ∈ Ψ → C.Holds x)
    (first : ParityResolution.Refutation Φ lines)
    (second : ParityResolution.Refutation Ψ lines) : False := by
  classical
  let Δ := Φ.filter (· ∈ Ψ)
  have shared : ParityResolution.Refutation Δ lines :=
    ⟨common_derivation (fun _ l r => by simp [Δ,l,r]) first.1 second.1,first.2⟩
  exact shared.sound ⟨x,fun C h => by
    obtain ⟨l,r⟩ := List.mem_filter.mp h
    exact holds _ l (of_decide_eq_true r)⟩
end Intersection

section Family
variable {V : Type} [Coded V]

def unit (v : V) (b : Bool) : Clause V := [(v,b)]
def rest (k v : V) (m : ℕ) : CNF V :=
  unit v true :: unit v false :: List.replicate m (unit k true)
def formula (k v : V) (m : ℕ) : CNF V := unit k true :: rest k v m
def witness (v : V) : List (LinearClause V) :=
  [[],(unit v true).toLinear,(unit v false).toLinear]

theorem family_size (k v : V) (m : ℕ) : (formula k v m).size = m+3 := by
  simp [formula,rest,unit,CNF.size]
  omega

theorem witness_ok (k v : V) (m : ℕ) :
    ParityResolution.Refutation (formula k v m).toLinear (witness v) := by
  have A : (unit v true).toLinear ∈ (formula k v m).toLinear := by
    simp [CNF.toLinear,formula,rest]
  have B : (unit v false).toLinear ∈ (formula k v m).toLinear := by
    simp [CNF.toLinear,formula,rest]
  have tail : Derivation (ParityResolution.Infers (formula k v m).toLinear)
      [(unit v true).toLinear,(unit v false).toLinear] :=
    (.cons (.cons .nil (.clause B) (by simp)) (.clause A) (by simp))
  refine ⟨tail.cons (.implied (A := (unit v true).toLinear)
    (B := (unit v false).toLinear) ?_) (by simp),List.mem_cons_self⟩
  intro x pos neg
  simp [unit,Clause.Holds] at pos neg
  exact (Bool.false_ne_true (neg.symm.trans pos)).elim

private theorem pair_cost {A B : Type} [Coded A] [Coded B] (a : A) (b : B) :
    codeLength (a,b) = codeLength a + codeLength b + 1 :=
  congrArg (·+1) List.length_append

theorem witness_bits (v : V) : codeLength (witness v) = 2*codeLength v+19 := by
  have nil (A : Type) [Coded A] : codeLength ([] : List A) = 1 := rfl
  simp only [witness,unit,Clause.toLinear,List.map_cons,List.map_nil,codeLength_cons,pair_cost,
    nil,show codeLength true = 3 by rfl,show codeLength false = 1 by rfl]
  omega

theorem no_common (k v w : V) (m : ℕ) (ne : v ≠ w) {lines : List (LinearClause V)}
    (a : ParityResolution.Refutation (formula k v m).toLinear lines)
    (b : ParityResolution.Refutation (formula k w m).toLinear lines) : False := by
  refine incompatible (fun _ => true) ?_ a b
  intro C hv hw
  suffices h : ∀ z : V, C ∈ (formula k z m).toLinear →
      C = (unit k true).toLinear ∨ C = (unit z true).toLinear ∨ C = (unit z false).toLinear by
    rcases h v hv with rfl | rfl | rfl
    · simp [unit,Clause.Holds]
    · simp [unit,Clause.Holds]
    · have bad := h w hw
      simp [unit,Clause.toLinear,ne] at bad
  intro z hz
  simp only [CNF.toLinear,formula,rest,List.map_cons,List.mem_cons,List.map_replicate,
    List.mem_replicate] at hz
  grind

def prefixBits (k : V) : List Bool := true :: encode (unit k true)

theorem first_clause (k v : V) (m : ℕ) :
    encode (formula k v m) = prefixBits k ++ encode (rest k v m) := rfl

theorem first_long (k : V) : codeLength k ≤ (prefixBits k).length := by
  change codeLength k ≤ codeLength (unit k true) + 1
  rw [unit,codeLength_cons,pair_cost]
  omega

/-- Any infinite type of names with an injective code admits arbitrarily
long names. This avoids any dependence on numerical properties of the code. -/
theorem long_name [Infinite V] (T : ℕ) : ∃ k : V, T ≤ codeLength k := by
  by_contra! small
  let f (v : V) : Fin T × (Fin T → Bool) :=
    (⟨codeLength v,small v⟩,fun i => (encode v).getD i.val false)
  have inj : Function.Injective f := by
    intro u v h
    have len : (encode u).length = (encode v).length := congrArg (fun a => a.1.val) h
    apply encode_injective
    refine List.ext_getElem len (fun i hu hv => ?_)
    have same := congrArg (fun a => a.2 (⟨i,hu.trans (small u)⟩ : Fin T)) h
    change (encode u).getD i false = (encode v).getD i false at same
    rwa [List.getD_eq_getElem _ _ hu,List.getD_eq_getElem _ _ hv] at same
  letI : Finite V := Finite.of_injective f inj
  exact not_finite V

def Writes (M : TuringMachine) (F : CNF V) (t : ℕ) : Prop :=
  ∃ R, ParityResolution.Refutation F.toLinear R ∧ M.Outputs (encode F) (encode R) t

/-- For every time bound, two inputs with constant-size refutations force a
failure by that deadline. There are exactly three unit clauses when m = 0. -/
theorem fail_by [Infinite V] (M : TuringMachine) (v w : V) (ne : v ≠ w) (m t : ℕ) :
    ∃ k : V, ¬ Writes M (formula k v m) t ∨ ¬ Writes M (formula k w m) t := by
  obtain ⟨k,hk⟩ := long_name (V := V) t
  refine ⟨k,?_⟩
  by_cases a : Writes M (formula k v m) t
  case neg => exact Or.inl a
  right
  obtain ⟨R,r,ra⟩ := a
  rintro ⟨S,s,sa⟩
  have run : M.run (encode (formula k v m)) t = M.run (encode (formula k w m)) t := by
    rw [first_clause,first_clause]
    exact same_run M _ _ _ _ (hk.trans (first_long k))
  have eq : R = S := encode_injective (ra.2.symm.trans ((congrArg (·.output) run).trans sa.2))
  exact no_common k v w m ne r (eq.symm ▸ s)


def Shortest (F : CNF V) (n : ℕ) : Prop :=
  IsLeast {j : ℕ | ∃ R, ParityResolution.Refutation F.toLinear R ∧ codeLength R = j} n

private theorem least_cost (F : CNF V) {R : List (LinearClause V)}
    (h : ParityResolution.Refutation F.toLinear R) :
    ∃ n ≤ codeLength R, Shortest F n := by
  classical
  have ex : ∃ j : ℕ, ∃ P, ParityResolution.Refutation F.toLinear P ∧ codeLength P = j :=
    ⟨_,R,h,rfl⟩
  exact ⟨Nat.find ex,Nat.find_min' ex ⟨R,h,rfl⟩,Nat.find_spec ex,fun _ hj => Nat.find_min' ex hj⟩

/-- No function of the literal count and the *minimum proof bits* can be a
deadline on this family. The two choice variables can be fixed in advance.
Taking m large handles any finite cutoff for the number of literals. -/
theorem obstruction [Infinite V] (M : TuringMachine) (B : ℕ → ℕ → ℕ)
    (v w : V) (ne : v ≠ w) (m : ℕ) :
    let K := 2 * max (codeLength v) (codeLength w) + 19
    ∃ F : CNF V, F.size = m+3 ∧ (∀ C ∈ F, C.length = 1) ∧
      (∃ R, ParityResolution.Refutation F.toLinear R ∧ R.length = 3 ∧ codeLength R ≤ K) ∧
      ∃ n ≤ K, Shortest F n ∧ ¬ Writes M F (B F.size n) := by
  intro K
  let t := ∑ j ∈ Finset.range (K+1), B (m+3) j
  obtain ⟨k,bad⟩ := fail_by M v w ne m t
  obtain ⟨u,short,fails⟩ : ∃ u : V, codeLength (witness u) ≤ K ∧ ¬ Writes M (formula k u m) t := by
    rcases bad with a | b
    · exact ⟨v,by rw [witness_bits]; unfold K; omega,a⟩
    · exact ⟨w,by rw [witness_bits]; unfold K; omega,b⟩
  have ok := witness_ok k u m
  obtain ⟨n,le,least⟩ := least_cost _ ok
  have nk := le.trans short
  refine ⟨formula k u m,family_size k u m,?_,⟨witness u,ok,rfl,short⟩,n,nk,least,?_⟩
  · intro C h
    simp only [formula,rest,List.mem_cons,List.mem_replicate] at h
    rcases h with rfl | rfl | rfl | ⟨_,rfl⟩ <;> rfl
  · rw [family_size]
    rintro ⟨R,r,run⟩
    have bound : B (m+3) n ≤ t :=
      Finset.single_le_sum (f := B (m+3)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    exact fails ⟨R,r,run.mono bound⟩

theorem unary_example (M : TuringMachine) (B : ℕ → ℕ → ℕ) :
    ∃ F : CNF ℕ, F.size = 3 ∧ (∀ C ∈ F, C.length = 1) ∧
      (∃ R, ParityResolution.Refutation F.toLinear R ∧ R.length = 3 ∧ codeLength R ≤ 25) ∧
      ∃ n ≤ 25, Shortest F n ∧ ¬ Writes M F (B F.size n) :=
  obstruction M B (0:ℕ) 1 (by decide) 0

#print axioms common_derivation
#print axioms same_run
#print axioms witness_bits
#print axioms witness_ok
#print axioms long_name
#print axioms obstruction
#print axioms unary_example
end Family
end DenseCNF.Search.ReadCost

end

/-!
# A refuter has to reach the final variable on both tapes

The common part consists of the three positive unit clauses on k, 0 and 1.
A final negative unit picks out one of the two small names. The variable
k can be arbitrarily expensive to read and is never needed in the proof.
-/

noncomputable section
namespace DenseCNF.Search.ReadCost
open Complexity ProofSystems

/-- If two runs eventually print different answers, then the shorter
computation must already have reached the cell after the shared prefix. -/
private theorem until_cell (M : TuringMachine) (p a b : List Bool) (t : ℕ) :
    (M.run (p ++ a) t = M.run (p ++ b) t ∧
      (M.run (p ++ a) t).inputHead ≤ p.length + 1) ∨
    ∃ i < t, (M.run (p ++ a) i).inputHead = p.length + 1 := by
  induction t with
  | zero => exact .inl ⟨rfl,Nat.le_add_left ..⟩
  | succ t ih =>
    rcases ih with ⟨eq,le⟩ | ⟨i,lt,hit⟩
    · by_cases visited : (M.run (p ++ a) t).inputHead = p.length + 1
      · exact .inr ⟨t,Nat.lt_succ_self t,visited⟩
      let c := M.run (p ++ a) t
      have near : c.inputHead ≤ p.length := by unfold c; omega
      have cell : TuringMachine.inputCell (p ++ a) c.inputHead =
          TuringMachine.inputCell (p ++ b) c.inputHead := by
        cases h : c.inputHead with
        | zero => rfl
        | succ i =>
          have hi : i < p.length := by omega
          simp only [TuringMachine.inputCell,List.getElem?_append_left hi]
      have move (d : Move) : ((c.inputHead : Int) + d.offset).toNat ≤ p.length + 1 := by
        cases d <;> simp only [Move.offset] <;> omega
      have room (d : Move) (z : List Bool) :
          min ((c.inputHead : Int) + d.offset).toNat ((p ++ z).length + 1) =
            ((c.inputHead : Int) + d.offset).toNat := by
        rw [List.length_append]
        exact Nat.min_eq_left ((move d).trans (by omega))
      left
      rw [TuringMachine.run,TuringMachine.run,← eq]
      change M.step (p ++ a) c = M.step (p ++ b) c ∧ (M.step (p ++ a) c).inputHead ≤ _
      refine ⟨by simp only [TuringMachine.step,cell,room],?_⟩
      simp only [TuringMachine.step]
      split
      · exact le
      · exact (Nat.min_le_left ..).trans (move _)
    · exact .inr ⟨i,by omega,hit⟩

theorem must_visit {M : TuringMachine} {p a b r s : List Bool} {t u : ℕ}
    (out : M.Outputs (p ++ a) r t) (other : M.Outputs (p ++ b) s u) (ne : r ≠ s) :
    p.length < t ∧ ∃ i < t, (M.run (p ++ a) i).inputHead = p.length + 1 := by
  have diff : M.run (p ++ a) t ≠ M.run (p ++ b) t := by
    intro eq
    have same : M.Outputs (p ++ b) r t := by
      unfold TuringMachine.Outputs
      rw [← eq]
      exact out
    exact ne (same.unique other)
  exact ⟨Nat.lt_of_not_ge fun h => diff (same_run M p a b t h),
    (until_cell M p a b t).resolve_left fun h => diff h.1⟩

def late (k v : ℕ) : CNF ℕ :=
  [unit k true, unit 0 true, unit 1 true, unit v false]

def front (k : ℕ) : List Bool :=
  prefixBits k ++ (prefixBits 0 ++ (prefixBits 1 ++ [true,true,true]))

theorem tape_zero (k : ℕ) : encode (late k 0) = front k ++ [false,false,false,false] := by
  simp only [front,List.append_assoc]
  rfl

theorem tape_one (k : ℕ) : encode (late k 1) =
    front k ++ [true,false,false,false,false,false] := by
  simp only [front,List.append_assoc]
  rfl

theorem front_length (k : ℕ) : (front k).length = 2*k+29 := by
  have pk : (prefixBits k).length = 2*k+8 := by
    have pair : codeLength (k,true) = codeLength k + codeLength true + 1 :=
      congrArg (·+1) List.length_append
    change codeLength (unit k true) + 1 = _
    rw [unit,codeLength_cons,pair,codeLength_eq k,size_enc_nat,
      show codeLength true = 3 by rfl,show codeLength ([] : Clause ℕ) = 1 by rfl]
  rw [front,List.length_append,pk]
  change 2*k+8+21 = _
  omega

theorem short_proofs (k v : ℕ) (hv : v = 0 ∨ v = 1) :
    (late k v).size = 4 ∧ ParityResolution.Refutation (late k v).toLinear (witness v) ∧
      (witness v).length = 3 ∧ codeLength (witness v) = 4*v+21 := by
  have A : (unit v true).toLinear ∈ (late k v).toLinear := by
    rcases hv with rfl | rfl <;> simp [CNF.toLinear,late]
  have B : (unit v false).toLinear ∈ (late k v).toLinear := by
    simp [CNF.toLinear,late]
  have tail : Derivation (ParityResolution.Infers (late k v).toLinear)
      [(unit v true).toLinear,(unit v false).toLinear] :=
    (.cons (.cons .nil (.clause B) (by simp)) (.clause A) (by simp))
  refine ⟨rfl,⟨tail.cons (.implied (A := (unit v true).toLinear)
    (B := (unit v false).toLinear) ?_) (by simp),List.mem_cons_self⟩,rfl,?_⟩
  · intro x pos neg
    simp [unit,Clause.Holds] at pos neg
    exact (Bool.false_ne_true (neg.symm.trans pos)).elim
  · rw [witness_bits,codeLength_eq v,size_enc_nat]
    omega

theorem distinct_proofs (k : ℕ) {r s : List (LinearClause ℕ)}
    (a : ParityResolution.Refutation (late k 0).toLinear r)
    (b : ParityResolution.Refutation (late k 1).toLinear s) : encode r ≠ encode s := by
  intro same
  obtain rfl := encode_injective same
  refine incompatible (fun _ => true) ?_ a b
  intro C hv hw
  simp only [CNF.toLinear,late,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · simp [unit,Clause.Holds]
  · simp [unit,Clause.Holds]
  · simp [unit,Clause.Holds]
  · simp [CNF.toLinear,late,unit,Clause.toLinear] at hw

/-- The first differing cell is the fourth bit from the end on one tape
and the sixth from the end on the other. Each run must read it. -/
theorem final_name {M : TuringMachine} {k t u : ℕ}
    (a : Writes M (late k 0) t) (b : Writes M (late k 1) u) :
    let x := encode (late k 0)
    let y := encode (late k 1)
    x.length = 2*k+33 ∧ y.length = 2*k+35 ∧
    x.length ≤ t+3 ∧ y.length ≤ u+5 ∧
    (∃ i < t, (M.run x i).inputHead = x.length - 3) ∧
    (∃ i < u, (M.run y i).inputHead = y.length - 5) := by
  obtain ⟨r,hr,run⟩ := a
  obtain ⟨s,hs,run'⟩ := b
  have diff := distinct_proofs k hr hs
  rw [tape_zero] at run
  rw [tape_one] at run'
  obtain ⟨lt,i,hi,seen⟩ := must_visit run run' diff
  obtain ⟨lt',j,hj,seen'⟩ := must_visit run' run (Ne.symm diff)
  dsimp only
  rw [tape_zero,tape_one]
  have len := front_length k
  simp only [List.length_append,List.length_cons,List.length_nil]
  refine ⟨by omega,by omega,by omega,by omega,⟨i,hi,?_⟩,⟨j,hj,?_⟩⟩
  · rw [seen]; omega
  · rw [seen']; omega

#print axioms must_visit
#print axioms front_length
#print axioms short_proofs
#print axioms distinct_proofs
#print axioms final_name
end DenseCNF.Search.ReadCost

end
