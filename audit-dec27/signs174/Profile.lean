import Switch
namespace Signs174
open ProofSystems
variable {I V : Type}

def profile (C : Clause V) := (C.map Prod.fst, (C.filter Prod.snd).length)

theorem shape (z x y : V) (b c : Bool) :
    (pin z x y b).map profile = (pin z x y c).map profile := by
  cases b <;> cases c <;> rfl

theorem counts (z x y : V) (b c : Bool) (test : Literal V → Bool) :
    ((pin z x y b).flatten.filter test).length =
    ((pin z x y c).flatten.filter test).length := by
  have step (l : Literal V) (ls : Clause V) :
      ((l :: ls).filter test).length = (ls.filter test).length + (if test l then 1 else 0) := by
    cases h : test l <;> simp [List.filter,h]
  have sum (a : Bool) :
      ((pin z x y a).flatten.filter test).length =
        (([(x,true),(y,true),(x,false),(y,false)].filter test).length +
        (if test (x,a) then 1 else 0) + (if test (y,!a) then 1 else 0) +
        (if test (z,true) then 1 else 0) + (if test (x,!a) then 1 else 0) +
        (if test (y,a) then 1 else 0) + (if test (z,false) then 1 else 0)) := by
    simp only [pin,List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,
      step,List.filter_nil,List.length_nil]
    omega
  rw [sum b,sum c]
  cases b <;> cases c <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem profile_invariant (z u : V) (x y : I → V) (J : List I)
    (D : CNF V) (R : List (Row I V)) (b c : I → Bool) (test : Literal V → Bool) :
    let A := full z u x y J D R b
    let B := full z u x y J D R c
    A.map profile = B.map profile ∧
      (A.flatten.filter test).length = (B.flatten.filter test).length := by
  have g : ∀ K : List I,
      let P := K.flatMap (fun i => pin z (x i) (y i) (b i))
      let Q := K.flatMap (fun i => pin z (x i) (y i) (c i))
      P.map profile = Q.map profile ∧
        (P.flatten.filter test).length = (Q.flatten.filter test).length := by
    intro K
    induction K with
    | nil => exact ⟨rfl,rfl⟩
    | cons i is ih =>
      obtain ⟨e,f⟩ := ih
      simp only [List.flatMap_cons,List.map_append,List.flatten_append,List.filter_append,
        List.length_append,e,f,shape z (x i) (y i) (b i) (c i),counts z (x i) (y i) (b i) (c i) test,
        and_self]
  obtain ⟨a,d⟩ := g J
  simp only [full,List.map_append,List.flatten_append,List.filter_append,List.length_append,a,d,and_self]

#print axioms shape
#print axioms counts
#print axioms profile_invariant
end Signs174
