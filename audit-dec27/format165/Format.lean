import Promise
import KeyCheck
import RamLinearTime.InMemory.OfLibrary

namespace RamLinearTime.Clean
open IncompleteDFA Complexity.WordRAM

/-- Reject the input unless it is an exact code, all fields are valid,
    and no source and letter occur twice as a transition key. -/
def fields (I : IncompleteDFA) (k : ℕ) : Prop :=
  (0 < k ∧ k ≤ I.states ∧ 0 < I.letters ∧ I.start < I.states) ∧
  (∀ q ∈ I.accepting, q < I.states) ∧
  (∀ e ∈ I.transitions, e.1 < I.states ∧ e.2.1 < I.letters ∧ e.2.2 < I.states) ∧
  I.accepting.Nodup ∧ I.transitions.Pairwise Equations.newKey

theorem unique {l : List (ℕ × ℕ × ℕ)} (h : l.Pairwise Equations.newKey)
    (q a u v : ℕ) (hu : (q,a,u) ∈ l) (hv : (q,a,v) ∈ l) : u = v := by
  induction l with
  | nil => simp at hu
  | cons e l ih =>
    obtain ⟨different, tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hu with rfl | hinU
    · rcases List.mem_cons.mp hv with h | hinV
      · exact (Prod.mk.inj (Prod.mk.inj h).2).2.symm
      · exact ((different _ hinV).elim (fun h => h rfl) (fun h => h rfl)).elim
    · rcases List.mem_cons.mp hv with rfl | hinV
      · exact ((different _ hinU).elim (fun h => h rfl) (fun h => h rfl)).elim
      · exact ih tail hinU hinV

theorem fields_iff (I : IncompleteDFA) (k : ℕ) :
    fields I k ↔ Proper I k ∧ I.transitions.Pairwise Equations.newKey := by
  constructor
  · rintro ⟨⟨pos,le,letters,start⟩,finals,inside,nodup,keys⟩
    exact ⟨⟨⟨pos,le⟩,letters,start,finals,nodup,inside,unique keys⟩,keys⟩
  · rintro ⟨ok,keys⟩
    exact ⟨⟨ok.targetStates.1,ok.targetStates.2,ok.alphabet,ok.initial⟩,
      ok.finalStates,ok.inRange,ok.finalUnique,keys⟩

theorem exact_code (x : Input) :
    StrictInput x ↔ x.entries = x.entries.getD 0 0 :: (decode x.entries).code ∧
      fields (decode x.entries) (x.entries.getD 0 0) := by
  constructor
  · rintro ⟨I,k,eq,ok⟩
    rw [eq, decode_code]
    exact ⟨rfl,(fields_iff I k).mpr ok⟩
  · rintro ⟨eq,ok⟩
    exact ⟨_,_,eq,(fields_iff _ _).mp ok⟩

section
variable {α : Type} {input : α → List ℕ} {x : α → Input}
  (hx : Listed input (fun a => (x a).length) fun a => (x a).entries)
include hx

theorem decided_finals :
    Decided input (fun a => (x a).length) fun a =>
      ∀ q ∈ (decode (x a).entries).accepting, q < (decode (x a).entries).states := by
  let l (a : α) := ((x a).entries.drop 5).take ((x a).entries.getD 4 0)
  have hl : Listed input (fun a => (x a).length) l := by const_time
  have index := within_index (input := input) (T := fun a => (x a).length)
  refine (decided_forall (N := fun a => (l a).length) hl.length (.of_le fun a => by simp [l])
    (fun a i => (l a).getD i 0 < (x a).entries.getD 1 0) (by const_time)).congr fun q => ?_
  change (∀ i ∈ l q.1, i < (x q.1).entries.getD 1 0) ↔ _
  constructor
  · intro h i hi
    simpa [hi] using h _ (List.getElem_mem hi)
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    simpa [hj] using h j hj

theorem decided_inside :
    Decided input (fun a => (x a).length) fun a =>
      ∀ e ∈ (decode (x a).entries).transitions, e.1 < (decode (x a).entries).states ∧
        e.2.1 < (decode (x a).entries).letters ∧ e.2.2 < (decode (x a).entries).states := by
  let n (a : α) := (x a).length
  have index := within_index (input := input) (T := n)
  have count : Computed input n fun a => (rest (x a).entries).length / 3 := by const_time
  have few : Affords n fun a => (rest (x a).entries).length / 3 :=
    .of_le fun a => by simp [n, Input.length]; omega
  simp only [List.forall_mem_map, List.mem_range]
  exact decided_forall count few (fun a j => let e := triple (rest (x a).entries) j; let I := decode (x a).entries
    e.1 < I.states ∧ e.2.1 < I.letters ∧ e.2.2 < I.states)
    (by dsimp only [triple]; const_time)

theorem checked :
    Decided input (fun a => (x a).length) fun a => StrictInput (x a) := by
  have index := within_index (input := input) (T := fun a => (x a).length)
  have test : Decided input (fun a => (x a).length) fun a =>
      fields (decode (x a).entries) ((x a).entries.getD 0 0) := by
    unfold fields
    exact .and (by dsimp only; const_time) (.and (decided_finals (x := x) hx)
      (.and (decided_inside (x := x) hx) (decided_keys (x := x) hx)))
  exact ((decided_wellFormed (x := x) hx).and test).congr fun q => exact_code (x q.1)

end

def ValidCodes : Language := {x | StrictInput x}
def StrictLanguage : Language := {x | x ∈ AutomatonReduction ∧ StrictInput x}

theorem valid_linear : ValidCodes ∈ DTIME fun n => n := by
  obtain ⟨M,C,out⟩ := (checked (x := id) (listed_input Input.entries Input.length)).exists_machine
  refine ⟨M,C * 3,fun x => (out x).mono ?_⟩
  change C * (x.length + (scale x.entries).log2 + 1) ≤ C * 3 * x.length
  rw [x.scale_eq, mul_assoc]
  exact Nat.mul_le_mul_left _ (by have : 2 ≤ x.length := x.two_le; have := x.length.log2_le_self; omega)

theorem strict_linear : StrictLanguage ∈ NTIME fun n => n := by
  obtain ⟨hx, hr⟩ := (listed_input (fun a : Input × List ℕ => join a.1.entries a.2) fun a => a.1.length).unjoin
  convert mem_NTIME_of_decided (c := 1) (k := 1)
    (R := fun x r => StrictInput x ∧
      (decode x.entries).Labelled (x.entries.getD 0 0) fun q => r.getD q 0 % x.length)
    ((checked (x := Prod.fst) hx).and (decided_labelled (x := Prod.fst) hx (fun a q => a.2.getD q 0 % a.1.length)
      (by const_time) fun a _ => Nat.mod_lt _ (Nat.zero_lt_of_lt a.1.two_le)))
  refine Set.ext fun x => ⟨fun ⟨⟨I,k,eq,reduces⟩,ok⟩ => ?_, fun ⟨r,_,ok,labelled⟩ =>
    ⟨⟨_,_,((exact_code x).mp ok).1,labelled.reducesTo⟩,ok⟩⟩
  obtain ⟨label, le, labelled⟩ := reduces.exists_labelled
  have small (q) : label q < x.length := (le q).trans_lt (x.small k (by simp [eq]))
  have states : I.states < x.length := x.small _ (by simp [eq, code])
  have decoded : x.entries.getD 0 0 = k ∧ decode x.entries = I := eq ▸ ⟨rfl, decode_code I k⟩
  refine ⟨(List.range x.length).map label, by simp [strings, small], ok, ?_⟩
  rw [decoded.1, decoded.2]
  exact labelled _ fun q lt => by simp [lt.trans states, Nat.mod_eq_of_lt (small q)]

theorem strict_hard : ¬ Easy StrictLanguage := by
  rintro ⟨M,T,decides,small⟩
  refine strict_lower_bound ⟨M,T,fun x hx => ?_,small⟩
  have iff : x ∈ StrictLanguage ↔ x ∈ AutomatonReduction := ⟨And.left, fun h => ⟨h,hx⟩⟩
  simpa only [iff] using decides x

theorem repaired :
    (ValidCodes ∈ (DTIME fun n => n) ∧ StrictLanguage ∈ (NTIME fun n => n) ∧ ¬ Easy StrictLanguage) ∧
    (ValidCodes ∈ (InMemory.DTIME fun n => n) ∧ StrictLanguage ∈ (InMemory.NTIME fun n => n) ∧
      ¬ InMemory.Easy StrictLanguage) :=
  ⟨⟨valid_linear,strict_linear,strict_hard⟩,
    ⟨InMemory.subset_DTIME valid_linear,InMemory.subset_NTIME strict_linear,
      fun h => strict_hard (InMemory.Easy.library h)⟩⟩

#print axioms unique
#print axioms fields_iff
#print axioms exact_code
#print axioms decided_finals
#print axioms decided_inside
#print axioms checked
#print axioms valid_linear
#print axioms strict_linear
#print axioms strict_hard
#print axioms repaired
end RamLinearTime.Clean

namespace RamLinearTime.Clean
open IncompleteDFA

/-- One state, one letter, one loop written m times. No final states. -/
def repeated (m : ℕ) : IncompleteDFA :=
  ⟨1,1,0,[],List.replicate m (0,0,0)⟩

def word (m : ℕ) : Input where
  entries := 1 :: (repeated m).code
  two_le := by rw [List.length_cons,Equations.encoded_count]; omega
  small := by
    rw [List.length_cons,Equations.encoded_count]
    intro a ha
    simp [repeated, code, List.mem_flatMap, List.mem_replicate] at ha
    simp [repeated]
    omega

theorem range_only (m : ℕ) : Proper (repeated m) 1 := by
  refine ⟨⟨Nat.one_pos,le_rfl⟩,Nat.one_pos,Nat.one_pos,by simp [repeated],by simp [repeated],?_,?_⟩
  · intro e he
    have eq : e = (0,0,0) := (List.mem_replicate.mp he).2
    subst e
    exact ⟨Nat.one_pos,Nat.one_pos,Nat.one_pos⟩
  · intro q a u v hu hv
    have u0 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) (List.mem_replicate.mp hu).2
    have v0 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) (List.mem_replicate.mp hv).2
    exact u0.trans v0.symm

theorem original_yes (m : ℕ) : word m ∈ AutomatonReduction := by
  refine ⟨repeated m, 1, rfl, Labelled.reducesTo (label := fun _ => 0) ?_⟩
  refine ⟨⟨Nat.one_pos,Nat.one_pos⟩,fun e he => ?_,?_,?_,?_⟩
  · obtain ⟨s,l,t⟩ := (range_only m).inRange e he
    exact ⟨s,l,t,fun _ => Nat.one_pos⟩
  · intro e he e' he' _
    rw [(List.mem_replicate.mp he).2,(List.mem_replicate.mp he').2]
  · intro e _ e' _ _
    rfl
  · intro i _ j _ _
    simp [repeated]

theorem changed (m : ℕ) :
    (word m).length = 5 + 3*m ∧ word m ∈ AutomatonReduction ∧
    (word m ∈ StrictLanguage ↔ m ≤ 1) := by
  refine ⟨?_,original_yes m,?_⟩
  · change (repeated m).code.length + 1 = _
    rw [Equations.encoded_count]
    simp only [repeated,List.length_nil,List.length_replicate]
    omega
  · change word m ∈ AutomatonReduction ∧ StrictInput (word m) ↔ _
    rw [and_iff_right (original_yes m), exact_code]
    change ((1 :: (repeated m).code) = 1 :: (decode (1 :: (repeated m).code)).code ∧
      fields (decode (1 :: (repeated m).code)) 1) ↔ _
    rw [decode_code, and_iff_right rfl, fields_iff, and_iff_right (range_only m)]
    cases m with
    | zero => simp [repeated]
    | succ m =>
      cases m with
      | zero => simp [repeated]
      | succ m =>
        simp [repeated,List.replicate_succ,List.pairwise_cons,Equations.newKey]

/-- The only accepting ID is nonexistent. The input words are legal. -/
theorem invalid_final :
    ∃ x : Input, x.entries = [1,1,1,0,1,1] ∧ x ∈ AutomatonReduction ∧ x ∉ StrictLanguage := by
  let I : IncompleteDFA := ⟨1,1,0,[1],[]⟩
  let x : Input := ⟨[1,1,1,0,1,1], by decide, by simp⟩
  have lab : I.Labelled 1 (fun _ => 0) := by
    simp [I,Labelled,Determines,List.range_succ]
  refine ⟨x,rfl,⟨I,1,rfl,lab.reducesTo⟩,fun h => ?_⟩
  have shape : x.entries = 1 :: I.code := rfl
  have ok := ((exact_code x).mp h.2).2
  rw [shape,decode_code,List.getD_cons_zero] at ok
  exact (Nat.lt_irrefl 1) (ok.2.1 1 (by simp [I]))

#print axioms invalid_final
#print axioms original_yes
#print axioms changed
end RamLinearTime.Clean
