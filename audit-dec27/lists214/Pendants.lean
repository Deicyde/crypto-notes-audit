import Std

namespace Audit214

/- A finite list of edges with vertex names in Nat. A weight is supplied by
   the index of the edge. We work with integers, embedded in the reals
   for the two examples. -/
abbrev Graph := List (List Nat)

def Regular (g : Graph) (r : Nat) : Prop :=
  g.Nodup ∧ (∀ e ∈ g, e.Nodup ∧ e.length = r) ∧
  (∀ e ∈ g, ∀ f ∈ g, e ≠ f → ∃ v ∈ e, v ∉ f) ∧
    ∀ e ∈ g, ∃ f ∈ g, e ≠ f ∧ ∃ v ∈ e, v ∈ f

def total (g : Graph) (w : Nat → Int) (v : Nat) : Int :=
  ((g.zipIdx).map (fun x => if v ∈ x.1 then w x.2 else 0)).sum

def Fails (g : Graph) (w : Nat → Int) (a : Nat → Int) : Prop :=
  ∃ e ∈ g, ∃ S : Int, ∀ v ∈ e, a v + total g w v = S

/-- The first four edges are the core. A pendant at junction j contains
    j and its own three fresh vertices. -/
def four : Graph :=
  [[0,4,5,7], [1,6,7,8], [2,4,6,8], [3,5,7,8],
   [0,9,10,11], [1,12,13,14], [2,15,16,17], [3,18,19,20],
   [4,21,22,23], [5,24,25,26], [6,27,28,29],
   [7,30,31,32], [8,33,34,35]]

/-- The analogous star with one central edge and three pendants. -/
def three : Graph := [[0,1,2],[0,3,4],[1,5,6],[2,7,8]]
def offset (v : Nat) : Int := if v < 3 then -(v : Int)-1 else 0

theorem four_regular : Regular four 4 := by
  unfold Regular four
  decide

theorem three_regular : Regular three 3 := by
  unfold Regular three
  decide

def Ban (a b c d : Int) : Prop :=
  a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨
    a+c = 0 ∨ a+d = 0 ∨ b+c = 0 ∨ a+b+d = 0 ∨ b+c+d = 0

theorem cover (a b c d : Int) (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2)
    (hc : -2 ≤ c ∧ c ≤ 0) (hd : -2 ≤ d ∧ d ≤ 0) : Ban a b c d := by
  unfold Ban
  omega

theorem four_bad (w : Nat → Int)
    (ha : 0 ≤ w 0 ∧ w 0 ≤ 2) (hb : 0 ≤ w 1 ∧ w 1 ≤ 2)
    (hc : -2 ≤ w 2 ∧ w 2 ≤ 0) (hd : -2 ≤ w 3 ∧ w 3 ≤ 0) :
    Fails four w (fun _ => 0) := by
  have h := cover _ _ _ _ ha hb hc hd
  rcases h with h|h|h|h|h|h|h|h|h
  · refine ⟨[0,9,10,11],by unfold four; decide,w 4,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [total, four, List.zipIdx] <;> omega
  · refine ⟨[1,12,13,14],by unfold four; decide,w 5,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [total, four, List.zipIdx] <;> omega
  · refine ⟨[2,15,16,17],by unfold four; decide,w 6,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [total, four, List.zipIdx] <;> omega
  · refine ⟨[3,18,19,20],by unfold four; decide,w 7,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [total, four, List.zipIdx] <;> omega
  · refine ⟨[4,21,22,23],by unfold four; decide,w 8,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [total, four, List.zipIdx] <;> omega
  · refine ⟨[5,24,25,26],by unfold four; decide,w 9,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [total, four, List.zipIdx] <;> omega
  · refine ⟨[6,27,28,29],by unfold four; decide,w 10,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [total, four, List.zipIdx] <;> omega
  · refine ⟨[7,30,31,32],by unfold four; decide,w 11,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [total, four, List.zipIdx] <;> omega
  · refine ⟨[8,33,34,35],by unfold four; decide,w 12,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [total, four, List.zipIdx] <;> omega

theorem three_bad (w : Nat → Int) (h : 1 ≤ w 0 ∧ w 0 ≤ 3) :
    Fails three w offset := by
  have cases : w 0 = 1 ∨ w 0 = 2 ∨ w 0 = 3 := by omega
  rcases cases with h|h|h
  · refine ⟨[0,3,4],by unfold three; decide,w 1,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl <;> simp [total, three, offset, List.zipIdx] <;> omega
  · refine ⟨[1,5,6],by unfold three; decide,w 2,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl <;> simp [total, three, offset, List.zipIdx] <;> omega
  · refine ⟨[2,7,8],by unfold three; decide,w 3,?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl <;> simp [total, three, offset, List.zipIdx] <;> omega

#print axioms four_regular
#print axioms three_regular
#print axioms cover
#print axioms four_bad
#print axioms three_bad
end Audit214
