import Shared.Complexity.Definitions.Encoding
import Shared.ProofSystems.CNF

/-! Tape bits under a swap of two adjacent, opposite signs. -/
noncomputable section
namespace Signs174
open Complexity ProofSystems

/-- Compare the two tapes position by position, counting any unmatched
suffix. The conclusions below also prove that there is no unmatched suffix. -/
def distance : List Bool → List Bool → Nat
  | [], t => t.length
  | _ :: as, [] => as.length + 1
  | a :: as, b :: bs => (if a = b then 0 else 1) + distance as bs

theorem identical (t : List Bool) : distance t t = 0 := by
  induction t with
  | nil => rfl
  | cons _ _ ih => simp [distance,ih]

theorem common (p a b : List Bool) : distance (p ++ a) (p ++ b) = distance a b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [distance,ih]

def pairs : Nat → List Bool
  | 0 => []
  | k+1 => true :: false :: pairs k

theorem last_pair (k : Nat) : pairs (k+1) = pairs k ++ [true,false] := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun t => true :: false :: t) ih

theorem unary (y : Nat) : encode y = pairs y ++ [false] := by
  induction y with
  | zero => rfl
  | succ k ih =>
    change (Tree.ofList (List.replicate (k+1) .nil)).word = _
    rw [List.replicate_succ]
    exact congrArg (fun t => true :: false :: t) ih

/-- Start at the first sign. Two node bits open the next list cell and
literal pair. The suffix starts immediately after the second sign. -/
def block (y : Nat) (b : Bool) (t : List Bool) :=
  encode b ++ [true,true] ++ encode y ++ encode (!b) ++ t

theorem inner (y : Nat) (b : Bool) (t : List Bool) :
    distance (block y b t) (block y (!b) t) = if y = 0 then 4 else 6 := by
  cases y with
  | zero =>
    have a : block 0 false t = false :: true :: true :: false :: true :: false :: false :: t := rfl
    have d : block 0 true t = true :: false :: false :: true :: true :: false :: false :: t := rfl
    cases b <;> simp [a,d,distance,identical]
  | succ k =>
    have a : block (k+1) false t = false :: true :: true :: true :: false ::
        (pairs k ++ false :: true :: false :: false :: t) := by
      rw [block,unary]
      simp only [List.append_assoc]
      rfl
    have d : block (k+1) true t = true :: false :: false :: true :: true ::
        (pairs k ++ true :: false :: false :: false :: t) := by
      rw [block,unary,last_pair]
      simp only [List.append_assoc]
      rfl
    cases b <;> simp [a,d,distance,common,identical]

theorem literal (x : Nat) (b : Bool) (r : Clause Nat) :
    encode ((x,b) :: r) = [true,true] ++ encode x ++ encode b ++ encode r := rfl

/-- The tail of the clause and the bits before and after the clause are arbitrary. -/
theorem swapped (x y : Nat) (b : Bool) (r : Clause Nat) (p t : List Bool) :
    let a := p ++ encode ((x,b) :: (y,!b) :: r) ++ t
    let d := p ++ encode ((x,!b) :: (y,b) :: r) ++ t
    a.length = d.length ∧ distance a d = if y = 0 then 4 else 6 := by
  have cut (s : Bool) :
      p ++ encode ((x,s) :: (y,!s) :: r) ++ t =
        (p ++ [true,true] ++ encode x) ++ block y s (encode r ++ t) := by
    rw [literal,literal]
    simp only [block,List.append_assoc]
  have other := cut (!b)
  rw [Bool.not_not] at other
  dsimp only
  rw [cut b,other,common,inner]
  refine ⟨?_,rfl⟩
  simp only [block,List.length_append,Bool.not_not]
  omega

theorem split (front : CNF Nat) : ∃ u : List Bool, ∀ tail : CNF Nat,
    encode (front ++ tail) = u ++ encode tail := by
  induction front with
  | nil => exact ⟨[],fun _ => rfl⟩
  | cons C cs ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨true :: (encode C ++ u),fun tail => ?_⟩
    change true :: (encode C ++ encode (cs ++ tail)) = _
    rw [hu,List.cons_append,List.append_assoc]

theorem cnf (x y z : Nat) (b c : Bool) (front back : CNF Nat) (p t : List Bool) :
    let a := p ++ encode (front ++ [(x,b),(y,!b),(z,c)] :: back) ++ t
    let d := p ++ encode (front ++ [(x,!b),(y,b),(z,c)] :: back) ++ t
    a.length = d.length ∧ distance a d = if y = 0 then 4 else 6 := by
  obtain ⟨u,hu⟩ := split front
  have head (C : Clause Nat) : encode (C :: back) = [true] ++ (encode C ++ encode back) := rfl
  dsimp only
  rw [hu,hu,head,head]
  simpa only [List.append_assoc] using swapped x y b [(z,c)] (p ++ u ++ [true]) (encode back ++ t)

#print axioms distance
#print axioms identical
#print axioms common
#print axioms pairs
#print axioms last_pair
#print axioms unary
#print axioms block
#print axioms inner
#print axioms literal
#print axioms swapped
#print axioms split
#print axioms cnf

end Signs174
