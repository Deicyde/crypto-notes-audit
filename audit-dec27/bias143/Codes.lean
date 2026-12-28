import Pinned
open Complexity
namespace Bias143

variable {X : Type} {n : Nat}

structure Step where
  l : Nat
  r : Nat
  op : Bool → Bool → Bool

abbrev Wire (X : Type) := X → Bool

def takeWire (xs : List (Wire X)) (i : Nat) : Wire X := xs[i]?.getD (fun _ => false)

def run (xs : List (Wire X)) : List Step → List (Wire X)
  | [] => xs
  | step::P =>
    let ys := run xs P
    (fun x => step.op (takeWire ys step.l x) (takeWire ys step.r x))::ys

theorem run_length (xs : List (Wire X)) (P : List Step) :
    (run xs P).length = xs.length + P.length := by
  induction P with
  | nil => simp [run]
  | cons s P ih => simp [run, ih, Nat.add_assoc]

theorem locate {w : Wire X} {ys : List (Wire X)} (mem : w ∈ ys) :
    ∃ i < ys.length, takeWire ys i = w := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
  exact ⟨i,h,by simp [takeWire,h]⟩

theorem encode {A S : Set (Wire X)} (xs : List (Wire X)) (initial : ∀ w ∈ A, w ∈ xs)
    (h : AddGates A n S) :
    ∃ P : List Step, P.length = n ∧
      (∀ z ∈ P, z.l < xs.length+n ∧ z.r < xs.length+n) ∧
      ∀ w ∈ S, w ∈ run xs P := by
  induction h with
  | start => exact ⟨[],rfl,by simp,initial⟩
  | @gate n S a b op _ ha hb ih =>
    obtain ⟨P,len,bd,all⟩ := ih
    obtain ⟨i,hi,ei⟩ := locate (all a ha)
    obtain ⟨j,hj,ej⟩ := locate (all b hb)
    rw [run_length,len] at hi hj
    refine ⟨⟨i,j,op⟩::P,by simp [len],?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | m
      · dsimp; omega
      · have := bd z m
        omega
    · intro w hw
      change w = (fun x => op (a x) (b x)) ∨ w ∈ S at hw
      rw [run,List.mem_cons]
      rcases hw with rfl | mem
      · exact .inl (by simp [ei,ej])
      · exact .inr (all w mem)

theorem output {A S : Set (Wire X)} (xs : List (Wire X)) (initial : ∀ w ∈ A, w ∈ xs)
    (h : AddGates A n S) {f : Wire X} (hf : f ∈ S) {cap : Nat} (limit : n ≤ cap) :
    ∃ P : List Step, P.length ≤ cap ∧
      (∀ z ∈ P, z.l < xs.length+cap ∧ z.r < xs.length+cap) ∧
      ∃ i < xs.length+cap, takeWire (run xs P) i = f := by
  obtain ⟨P,len,bd,all⟩ := encode xs initial h
  obtain ⟨i,hi,eq⟩ := locate (all f hf)
  rw [run_length,len] at hi
  exact ⟨P,by omega,fun z hz => by have := bd z hz; omega,i,by omega,eq⟩

#print axioms run_length
#print axioms locate
#print axioms encode
#print axioms output
end Bias143
