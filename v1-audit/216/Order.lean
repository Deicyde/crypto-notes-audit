import Bisection.Run.Segments

namespace Bisection.Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- With t = 0 the left side in tail_le_of_exceeds is just the old state. -/
noncomputable def ordered (c : Bool) (j : Nat) : Bool :=
  let P := state c j
  let Q := state c (j+1)
  exceeds (messageList.map Q.tail) P P 0

/-- Verify the two colors separately at each adjacent pair of saved states.
The separate declarations limit the kernel's peak memory consumption. -/
theorem both00 : ordered true 0 = true ∧ ordered false 0 = true := by decide +kernel
theorem both01 : ordered true 1 = true ∧ ordered false 1 = true := by decide +kernel
theorem both02 : ordered true 2 = true ∧ ordered false 2 = true := by decide +kernel
theorem both03 : ordered true 3 = true ∧ ordered false 3 = true := by decide +kernel
theorem both04 : ordered true 4 = true ∧ ordered false 4 = true := by decide +kernel
theorem both05 : ordered true 5 = true ∧ ordered false 5 = true := by decide +kernel
theorem both06 : ordered true 6 = true ∧ ordered false 6 = true := by decide +kernel
theorem both07 : ordered true 7 = true ∧ ordered false 7 = true := by decide +kernel
theorem both08 : ordered true 8 = true ∧ ordered false 8 = true := by decide +kernel
theorem both09 : ordered true 9 = true ∧ ordered false 9 = true := by decide +kernel
theorem both10 : ordered true 10 = true ∧ ordered false 10 = true := by decide +kernel
theorem both11 : ordered true 11 = true ∧ ordered false 11 = true := by decide +kernel
theorem both12 : ordered true 12 = true ∧ ordered false 12 = true := by decide +kernel
theorem both13 : ordered true 13 = true ∧ ordered false 13 = true := by decide +kernel
theorem both14 : ordered true 14 = true ∧ ordered false 14 = true := by decide +kernel
theorem both15 : ordered true 15 = true ∧ ordered false 15 = true := by decide +kernel
theorem both16 : ordered true 16 = true ∧ ordered false 16 = true := by decide +kernel
theorem both17 : ordered true 17 = true ∧ ordered false 17 = true := by decide +kernel
theorem both18 : ordered true 18 = true ∧ ordered false 18 = true := by decide +kernel
theorem both19 : ordered true 19 = true ∧ ordered false 19 = true := by decide +kernel
theorem both20 : ordered true 20 = true ∧ ordered false 20 = true := by decide +kernel
theorem both21 : ordered true 21 = true ∧ ordered false 21 = true := by decide +kernel
theorem both22 : ordered true 22 = true ∧ ordered false 22 = true := by decide +kernel
theorem both23 : ordered true 23 = true ∧ ordered false 23 = true := by decide +kernel
theorem both24 : ordered true 24 = true ∧ ordered false 24 = true := by decide +kernel
theorem both25 : ordered true 25 = true ∧ ordered false 25 = true := by decide +kernel
theorem both26 : ordered true 26 = true ∧ ordered false 26 = true := by decide +kernel
theorem both27 : ordered true 27 = true ∧ ordered false 27 = true := by decide +kernel
theorem both28 : ordered true 28 = true ∧ ordered false 28 = true := by decide +kernel
theorem both29 : ordered true 29 = true ∧ ordered false 29 = true := by decide +kernel
theorem both30 : ordered true 30 = true ∧ ordered false 30 = true := by decide +kernel
theorem both31 : ordered true 31 = true ∧ ordered false 31 = true := by decide +kernel
theorem both32 : ordered true 32 = true ∧ ordered false 32 = true := by decide +kernel
theorem both33 : ordered true 33 = true ∧ ordered false 33 = true := by decide +kernel
theorem both34 : ordered true 34 = true ∧ ordered false 34 = true := by decide +kernel
theorem both35 : ordered true 35 = true ∧ ordered false 35 = true := by decide +kernel
theorem both36 : ordered true 36 = true ∧ ordered false 36 = true := by decide +kernel
theorem both37 : ordered true 37 = true ∧ ordered false 37 = true := by decide +kernel
theorem both38 : ordered true 38 = true ∧ ordered false 38 = true := by decide +kernel
theorem both39 : ordered true 39 = true ∧ ordered false 39 = true := by decide +kernel
theorem both40 : ordered true 40 = true ∧ ordered false 40 = true := by decide +kernel
theorem both41 : ordered true 41 = true ∧ ordered false 41 = true := by decide +kernel
theorem both42 : ordered true 42 = true ∧ ordered false 42 = true := by decide +kernel
theorem both43 : ordered true 43 = true ∧ ordered false 43 = true := by decide +kernel
theorem both44 : ordered true 44 = true ∧ ordered false 44 = true := by decide +kernel
theorem both45 : ordered true 45 = true ∧ ordered false 45 = true := by decide +kernel
theorem both46 : ordered true 46 = true ∧ ordered false 46 = true := by decide +kernel
theorem both47 : ordered true 47 = true ∧ ordered false 47 = true := by decide +kernel
theorem both48 : ordered true 48 = true ∧ ordered false 48 = true := by decide +kernel
theorem both49 : ordered true 49 = true ∧ ordered false 49 = true := by decide +kernel
theorem both50 : ordered true 50 = true ∧ ordered false 50 = true := by decide +kernel
theorem both51 : ordered true 51 = true ∧ ordered false 51 = true := by decide +kernel
theorem both52 : ordered true 52 = true ∧ ordered false 52 = true := by decide +kernel
theorem both53 : ordered true 53 = true ∧ ordered false 53 = true := by decide +kernel
theorem both54 : ordered true 54 = true ∧ ordered false 54 = true := by decide +kernel
theorem both55 : ordered true 55 = true ∧ ordered false 55 = true := by decide +kernel
theorem both56 : ordered true 56 = true ∧ ordered false 56 = true := by decide +kernel
theorem both57 : ordered true 57 = true ∧ ordered false 57 = true := by decide +kernel
theorem both58 : ordered true 58 = true ∧ ordered false 58 = true := by decide +kernel
theorem both59 : ordered true 59 = true ∧ ordered false 59 = true := by decide +kernel
theorem both60 : ordered true 60 = true ∧ ordered false 60 = true := by decide +kernel

theorem all_ordered : ∀ j < 61, ordered true j = true ∧ ordered false j = true
  | 0, _ => both00
  | 1, _ => both01
  | 2, _ => both02
  | 3, _ => both03
  | 4, _ => both04
  | 5, _ => both05
  | 6, _ => both06
  | 7, _ => both07
  | 8, _ => both08
  | 9, _ => both09
  | 10, _ => both10
  | 11, _ => both11
  | 12, _ => both12
  | 13, _ => both13
  | 14, _ => both14
  | 15, _ => both15
  | 16, _ => both16
  | 17, _ => both17
  | 18, _ => both18
  | 19, _ => both19
  | 20, _ => both20
  | 21, _ => both21
  | 22, _ => both22
  | 23, _ => both23
  | 24, _ => both24
  | 25, _ => both25
  | 26, _ => both26
  | 27, _ => both27
  | 28, _ => both28
  | 29, _ => both29
  | 30, _ => both30
  | 31, _ => both31
  | 32, _ => both32
  | 33, _ => both33
  | 34, _ => both34
  | 35, _ => both35
  | 36, _ => both36
  | 37, _ => both37
  | 38, _ => both38
  | 39, _ => both39
  | 40, _ => both40
  | 41, _ => both41
  | 42, _ => both42
  | 43, _ => both43
  | 44, _ => both44
  | 45, _ => both45
  | 46, _ => both46
  | 47, _ => both47
  | 48, _ => both48
  | 49, _ => both49
  | 50, _ => both50
  | 51, _ => both51
  | 52, _ => both52
  | 53, _ => both53
  | 54, _ => both54
  | 55, _ => both55
  | 56, _ => both56
  | 57, _ => both57
  | 58, _ => both58
  | 59, _ => both59
  | 60, _ => both60
  | _ + 61, h => by omega

/-- Direct check of the schedule, independent of any printed decimal conversions. -/
def scheduleOK (i : Nat) : Bool :=
  let s := segment i
  let step := advance s.a₀ s.a₁ s.a₂
  let atRound (k : Nat) := Nat.repeat step k 0
  s.a₂ >= 1000000 && atRound s.rounds == 1000000 &&
    (List.range s.rounds).all (fun k => atRound k < atRound (k + 1))

theorem timing :
    (List.range 9).all scheduleOK = true ∧
    52 + ((List.range 9).map (fun i => (segment i).rounds)).sum = 238 ∧
    52 + ((List.range 8).map (fun i => (segment i).rounds)).sum = 148 := by
  decide +kernel

#print axioms all_ordered
#print axioms timing
end Bisection.Certificate
