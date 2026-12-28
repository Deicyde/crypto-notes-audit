import Switch
import Tape

/-! Combine both changed triples of every pin and the fixed clause blocks.
The bit distance is for the complete CNF encoding, not a sum of local edit costs. -/
noncomputable section
namespace Signs174
open ProofSystems Complexity

def frame (C : Clause Nat) : List Bool := true :: encode C

theorem serialize (F : CNF Nat) : encode F = F.flatMap frame ++ [false] := by
  induction F with
  | nil => rfl
  | cons C cs ih =>
    change true :: (encode C ++ encode cs) = _
    rw [ih,List.flatMap_cons,List.append_assoc]
    rfl

theorem concatenate (a b c d : List Bool) (eq : a.length = b.length) :
    distance (a ++ c) (b ++ d) = distance a b + distance c d := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [distance]
  | cons x xs ih =>
    cases b with
    | nil => simp at eq
    | cons y ys =>
      rw [List.cons_append,List.cons_append,distance,distance,ih ys (by simpa using eq),Nat.add_assoc]

def signs (C : Clause Nat) := C.map Prod.snd

def Stable (code : Clause Nat → List Bool) (k : Nat) : Prop :=
  ∀ x y z : Nat, y ≠ 0 → ∀ b c : Bool,
    let A := code [(x,b),(y,!b),(z,c)]
    let B := code [(x,!b),(y,b),(z,c)]
    A.length = B.length ∧ distance A B = k

theorem six : Stable frame 6 := by
  intro x y z h b c
  simpa [h,frame] using swapped x y b [(z,c)] [true] []

theorem two : Stable signs 2 := by
  intro x y z _ b c
  cases b <;> simp [signs,distance]

variable {code : Clause Nat → List Bool} {k : Nat}

theorem both (good : Stable code k) (x y z : Nat) (h : y ≠ 0) (b c : Bool) :
    let A := (pin z x y b).flatMap code
    let B := (pin z x y c).flatMap code
    A.length = B.length ∧ distance A B = (k+k)*(if b = c then 0 else 1) := by
  by_cases e : b = c
  · subst c; simp [identical]
  have ne : c = !b := by cases b <;> cases c <;> simp_all
  subst c
  have h1 := good x y z h b true
  have h2 := good x y z h (!b) false
  simp only [Bool.not_not] at h2
  simp only [pin,List.flatMap_cons,List.flatMap_nil,List.append_nil,Bool.not_not]
  rw [common,common,concatenate _ _ _ _ h1.1,h1.2,h2.2]
  simp [List.length_append,h1.1,h2.1,e]

variable {I : Type} (z u : Nat) (x y : I → Nat) (J : List I)
    (D : CNF Nat) (R : List (Row I Nat)) (b c : I → Bool)

theorem block_distance (good : Stable code k) (h : ∀ i, y i ≠ 0) :
    let A := (J.flatMap (fun i => pin z (x i) (y i) (b i))).flatMap code
    let B := (J.flatMap (fun i => pin z (x i) (y i) (c i))).flatMap code
    A.length = B.length ∧ distance A B = (k+k)*distance (J.map b) (J.map c) := by
  induction J with
  | nil => simp [distance]
  | cons i is ih =>
    obtain ⟨len,dist⟩ := ih
    have p := both good (x i) (y i) z (h i) (b i) (c i)
    simp only [List.flatMap_cons,List.flatMap_append,List.map_cons]
    rw [concatenate _ _ _ _ p.1,p.2,dist,distance]
    simp [p.1,len,Nat.mul_add]

theorem full_distance (good : Stable code k) (h : ∀ i, y i ≠ 0) (tail : List Bool) :
    let A := (full z u x y J D R b).flatMap code ++ tail
    let B := (full z u x y J D R c).flatMap code ++ tail
    A.length = B.length ∧ distance A B = (k+k)*distance (J.map b) (J.map c) := by
  obtain ⟨len,dist⟩ := block_distance z x y J b c good h
  simp only [full,List.flatMap_append,List.append_assoc]
  rw [common,concatenate _ _ _ _ len,dist,identical]
  simp [len]

theorem all_bits (h : ∀ i, y i ≠ 0) :
    let A := encode (full z u x y J D R b)
    let B := encode (full z u x y J D R c)
    A.length = B.length ∧ distance A B = 12*distance (J.map b) (J.map c) := by
  rw [serialize,serialize]
  exact full_distance z u x y J D R b c six h [false]

theorem all_signs (h : ∀ i, y i ≠ 0) :
    let A := (full z u x y J D R b).flatMap signs
    let B := (full z u x y J D R c).flatMap signs
    A.length = B.length ∧ distance A B = 4*distance (J.map b) (J.map c) := by
  simpa using full_distance z u x y J D R b c two h []

#print axioms serialize
#print axioms concatenate
#print axioms six
#print axioms two
#print axioms both
#print axioms block_distance
#print axioms full_distance
#print axioms all_bits
#print axioms all_signs
end Signs174
end
