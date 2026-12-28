import Format

namespace RamLinearTime.Missing
open IncompleteDFA

/-- The extra test checks only the declared accepting states. -/
def InRange (x : Input) : Prop :=
  ∀ q ∈ (decode x.entries).accepting, q < (decode x.entries).states

def Fixed : Language := {x | x ∈ AutomatonReduction ∧ InRange x}

def Delta : Language := {x | x ∈ AutomatonReduction ∧ ¬ InRange x}

/-- Apply an additional test to the input before checking the guessed labelling.
    The code equality is still required, even when the extra test is negative. -/
private theorem with_test (P : Input → Prop)
    (test : ∀ {α : Type} {input : α → List ℕ} {x : α → Input},
      Listed input (fun a => (x a).length) (fun a => (x a).entries) →
      Decided input (fun a => (x a).length) (fun a => P (x a))) :
    {x : Input | x ∈ AutomatonReduction ∧ P x} ∈ NTIME fun n => n := by
  obtain ⟨hx, hr⟩ := (listed_input (fun a : Input × List ℕ => join a.1.entries a.2) fun a => a.1.length).unjoin
  let R (x : Input) (r : List ℕ) := P x ∧ x.entries = x.entries.getD 0 0 :: (decode x.entries).code ∧
    (decode x.entries).Labelled (x.entries.getD 0 0) fun q => r.getD q 0 % x.length
  have linear := mem_NTIME_of_decided (c := 1) (k := 1) (R := R)
    ((test (x := Prod.fst) hx).and ((decided_wellFormed (x := Prod.fst) hx).and
      (decided_labelled (x := Prod.fst) hx (fun a q => a.2.getD q 0 % a.1.length)
        (by const_time) fun a _ => Nat.mod_lt _ (Nat.zero_lt_of_lt a.1.two_le))))
  suffices same : {x : Input | x ∈ AutomatonReduction ∧ P x} =
      {x : Input | ∃ r ∈ strings (x.length ^ 1) (1 * x.length), R x r} by
    rw [same]
    exact linear
  apply Set.ext
  intro x
  change (x ∈ AutomatonReduction ∧ P x) ↔ ∃ r ∈ strings (x.length ^ 1) (1 * x.length), R x r
  constructor
  case mpr =>
    rintro ⟨r,_,ok,eq,labelled⟩
    exact ⟨⟨_,_,eq,labelled.reducesTo⟩,ok⟩
  rintro ⟨⟨I,k,eq,reduces⟩,ok⟩
  obtain ⟨label, le, labelled⟩ := reduces.exists_labelled
  have small (q) : label q < x.length := (le q).trans_lt (x.small k (by simp [eq]))
  have states : I.states < x.length := x.small _ (by simp [eq, code])
  have decoded : x.entries.getD 0 0 = k ∧ decode x.entries = I := eq ▸ ⟨rfl, decode_code I k⟩
  refine ⟨(List.range x.length).map label, by simp [strings, small], ok, ?_⟩
  rw [decoded.1, decoded.2]
  exact ⟨eq, labelled _ fun q lt => by simp [lt.trans states, Nat.mod_eq_of_lt (small q)]⟩

theorem bounds : Fixed ∈ (NTIME fun n => n) ∧ Delta ∈ (NTIME fun n => n) := by
  refine ⟨with_test InRange ?_, with_test (fun x => ¬ InRange x) ?_⟩
  · intro α input x hx
    exact Clean.decided_finals (x := x) hx
  · intro α input x hx
    exact (Clean.decided_finals (x := x) hx).not

theorem fixed_hard : ¬ Easy Fixed := by
  rintro ⟨M,T,decides,small⟩
  refine strict_lower_bound ⟨M,T,fun x hx => ?_,small⟩
  have ok : InRange x := ((Clean.exact_code x).mp hx).2.2.1
  have iff : x ∈ Fixed ↔ x ∈ AutomatonReduction := ⟨And.left, fun h => ⟨h,ok⟩⟩
  simpa only [iff] using decides x

#print axioms bounds
#print axioms fixed_hard
end RamLinearTime.Missing

namespace RamLinearTime.Missing
open IncompleteDFA Complexity.WordRAM

/-- Keep every field except the accepting list. Add the first invalid ID.
    The length in the header is recomputed by the source serializer. -/
def addOne (I : IncompleteDFA) : IncompleteDFA :=
  { I with accepting := I.states :: I.accepting }

def OneError (y : Input) : Prop :=
  ∃ (I : IncompleteDFA) (k : ℕ), Proper I k ∧ I.transitions.Pairwise Equations.newKey ∧
    y.entries = k :: (addOne I).code

theorem only_one (I : IncompleteDFA) {k : ℕ} (ok : Proper I k) :
    (addOne I).accepting.Nodup ∧
    (∀ q ∈ (addOne I).accepting, ¬q < I.states ↔ q = I.states) := by
  have absent : I.states ∉ I.accepting := fun h => (Nat.lt_irrefl _) (ok.finalStates _ h)
  refine ⟨List.nodup_cons.mpr ⟨absent,ok.finalUnique⟩,?_⟩
  intro q h
  rcases List.mem_cons.mp h with rfl | mem
  · simp
  · have := ok.finalStates _ mem
    omega

theorem unchanged (I : IncompleteDFA) (k : ℕ) :
    (addOne I).ReducesTo k ↔ I.ReducesTo k := by
  have same (q : Fin I.states) : q.val ∈ (addOne I).accepting ↔ q.val ∈ I.accepting :=
    List.mem_cons.trans (or_iff_right (Nat.ne_of_lt q.isLt))
  constructor
  · rintro ⟨A,B,e,s,f,r⟩
    exact ⟨A,B,e,s,fun q => (f q).trans (same q),r⟩
  · rintro ⟨A,B,e,s,f,r⟩
    exact ⟨A,B,e,s,fun q => (f q).trans (same q).symm,r⟩

theorem outside {y : Input} (h : OneError y) : ¬ InRange y := by
  obtain ⟨I,k,_,_,eq⟩ := h
  unfold InRange
  rw [eq,decode_code]
  exact fun ok => (Nat.lt_irrefl _) (ok I.states (List.mem_cons_self ..))

theorem on_bad {y : Input} (h : OneError y) :
    y ∉ Fixed ∧ (y ∈ Delta ↔ y ∈ AutomatonReduction) :=
  ⟨fun yes => outside h yes.2,And.left,fun yes => ⟨yes,outside h⟩⟩

theorem encoded {x : Input} {I : IncompleteDFA} {k : ℕ} (e : x.entries = k :: I.code) :
    x ∈ AutomatonReduction ↔ I.ReducesTo k := by
  constructor
  · rintro ⟨J,l,f,h⟩
    obtain ⟨rfl,same⟩ := List.cons.inj (e.symm.trans f)
    rwa [code_injective same]
  · exact fun h => ⟨I,k,e,h⟩

abbrev Good := {x : Input // StrictInput x}

/-- The transformation on raw words, using just two header entries. -/
def insertID (w : List ℕ) : List ℕ :=
  w.take 4 ++ ((w.getD 4 0 + 1) :: w.getD 1 0 :: w.drop 5)

theorem insert_code (I : IncompleteDFA) (k : ℕ) :
    insertID (k :: I.code) = k :: (addOne I).code := by
  simp [insertID,code,addOne]

theorem one_more (i : Good) :
    (insertID i.val.entries).length = i.val.length + 1 := by
  obtain ⟨I,k,e,_⟩ := i.property
  unfold Input.length
  rw [e,insert_code,List.length_cons,List.length_cons,Equations.encoded_count,Equations.encoded_count]
  simp only [addOne,List.length_cons]
  omega

def changeInput (i : Good) : Input where
  entries := insertID i.val.entries
  two_le := by rw [one_more]; have h : 2 ≤ i.val.length := i.val.two_le; omega
  small := by
    rw [one_more]
    intro q mem
    rcases List.mem_append.mp mem with first | rest
    · exact Nat.lt_succ_of_lt (i.val.small q ((List.take_sublist ..).subset first))
    rcases List.mem_cons.mp rest with rfl | tail
    · exact Nat.succ_lt_succ (i.val.getD_lt (List.Subset.refl _) 4)
    rcases List.mem_cons.mp tail with rfl | last
    · exact Nat.lt_succ_of_lt (i.val.getD_lt (List.Subset.refl _) 1)
    · exact Nat.lt_succ_of_lt (i.val.small q ((List.drop_sublist ..).subset last))

theorem transfer (i : Good) :
    OneError (changeInput i) ∧ (changeInput i).length = i.val.length + 1 ∧
    (changeInput i ∈ AutomatonReduction ↔ i.val ∈ AutomatonReduction) := by
  obtain ⟨I,k,e,proper,keys⟩ := i.property
  have out : (changeInput i).entries = k :: (addOne I).code := by
    change insertID i.val.entries = _
    rw [e,insert_code]
  exact ⟨⟨I,k,proper,keys,out⟩,one_more i,(encoded out).trans ((unchanged I k).trans (encoded e).symm)⟩

theorem writer : Listed (fun i : Good => i.val.entries) (fun i => i.val.length)
    fun i => (changeInput i).entries := by
  have hx := listed_input (fun i : Good => i.val.entries) (fun i => i.val.length)
  change Listed (fun i : Good => i.val.entries) (fun i => i.val.length) fun i => insertID i.val.entries
  unfold insertID
  const_time

/-- Correctness and time matter only for genuine codes with the one bad ID. -/
def FastOnError (L : Language) : Prop :=
  ∃ (M : Machine) (F : ℕ → ℕ), Small F ∧ ∀ y : Input, OneError y →
    M.Outputs y.entries (verdict (y ∈ L)) (F y.length)

theorem on_error_hard {L : Language}
    (agree : ∀ y : Input, OneError y → (y ∈ L ↔ y ∈ AutomatonReduction)) :
    ¬ FastOnError L := by
  rintro ⟨M,F,small,decides⟩
  obtain ⟨G,small,covers⟩ := Small.stretch small 1
  have fits (i : Good) : (changeInput i).length ≤ 1 * (i.val.length + 1) := by
    rw [(transfer i).2.1,one_mul]
  obtain ⟨V,C,outputs⟩ := (decided_of_outputs (x := changeInput) (T := fun i : Good => G i.val.length)
    (fun i => decides (changeInput i) (transfer i).1)
    (writer.mono (.of_le fun i => (covers _).1)) (.of_le fun i => (covers _).2 _ (fits i))).exists_machine
  refine strict_lower_bound ⟨V,fun n => C * 3 * G n,fun x hx => ?_,small.const_mul _⟩
  let i : Good := ⟨x,hx⟩
  have out : V.Outputs x.entries (verdict (changeInput i ∈ L))
      (C * (G x.length + (scale x.entries).log2 + 1)) := outputs i
  have iff : changeInput i ∈ L ↔ x ∈ AutomatonReduction :=
    (agree _ (transfer i).1).trans (transfer i).2.2
  rw [iff,x.scale_eq] at out
  refine out.mono ((Nat.mul_le_mul_left C ?_).trans_eq (mul_assoc ..).symm)
  linarith [(covers x.length).1,x.length.log2_le_self,show 2 ≤ x.length from x.two_le]

theorem separates_on_error :
    (∀ x : Input, OneError x → x ∉ Fixed) ∧
    ¬ FastOnError AutomatonReduction ∧ ¬ FastOnError Delta :=
  ⟨fun _ h => (on_bad h).1,on_error_hard (fun _ _ => Iff.rfl),on_error_hard (fun _ h => (on_bad h).2)⟩

theorem delta_hard : ¬ Easy Delta := by
  rintro ⟨M,F,ok,small⟩
  exact separates_on_error.2.2 ⟨M,F,small,fun x _ => ok x⟩

theorem main_effect :
    (∀ x, x ∈ Delta ↔ (x ∈ AutomatonReduction ∧ x ∉ Fixed)) ∧
    (Fixed ∈ (NTIME fun n => n) ∧ ¬ Easy Fixed) ∧
    (Delta ∈ (NTIME fun n => n) ∧ ¬ Easy Delta) ∧
    (Fixed ∈ (InMemory.NTIME fun n => n) ∧ ¬ InMemory.Easy Fixed) ∧
    (Delta ∈ (InMemory.NTIME fun n => n) ∧ ¬ InMemory.Easy Delta) := by
  refine ⟨?_,⟨bounds.1,fixed_hard⟩,⟨bounds.2,delta_hard⟩,
    ⟨InMemory.subset_NTIME bounds.1,fun h => fixed_hard (InMemory.Easy.library h)⟩,
    ⟨InMemory.subset_NTIME bounds.2,fun h => delta_hard (InMemory.Easy.library h)⟩⟩
  intro x
  exact ⟨fun h => ⟨h.1,fun yes => h.2 yes.2⟩,fun h => ⟨h.1,fun ok => h.2 ⟨h.1,ok⟩⟩⟩

#print axioms only_one
#print axioms unchanged
#print axioms outside
#print axioms on_bad
#print axioms encoded
#print axioms insert_code
#print axioms one_more
#print axioms transfer
#print axioms writer
#print axioms on_error_hard
#print axioms separates_on_error
#print axioms delta_hard
#print axioms main_effect
end RamLinearTime.Missing
