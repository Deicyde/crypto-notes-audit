import Std

/-! Two graphs whose cut profiles agree. The involution on masks preserves the
size of the chosen side and the number of edges of the graph crossing the cut.
All finite comparisons are checked by the kernel. -/
namespace Seven180
abbrev Graph := List (Nat × Nat)
def G : Graph := [(0,1),(0,2),(0,4),(1,3),(1,4),(2,3),(2,5),(4,6)]
def H : Graph := [(0,1),(0,2),(0,4),(1,3),(1,4),(2,3),(2,5),(3,6)]

def adj (g : Graph) (i j : Nat) : Bool := g.contains (i,j) || g.contains (j,i)
def vertices := List.range 7
def special (g : Graph) (i : Nat) : Bool :=
  let s := vertices.filter (adj g i)
  s.length == 2 && s.any fun j => s.any (adj g j)

theorem different : vertices.filter (special G) = [] ∧ vertices.filter (special H) = [4] := by
  decide +kernel

def profile (g : Graph) (x : Fin 128) : Nat × Nat :=
  let b := x.val.testBit
  ((vertices.filter b).length,(g.filter fun e => b e.1 != b e.2).length)

def matchMask (x : Fin 128) : Fin 128 :=
  match x.val with
  | 8 => 16
  | 9 => 20
  | 10 => 17
  | 11 => 21
  | 12 => 18
  | 13 => 49
  | 14 => 50
  | 15 => 23
  | 16 => 8
  | 17 => 10
  | 18 => 12
  | 19 => 44
  | 20 => 9
  | 21 => 11
  | 22 => 41
  | 23 => 15
  | 40 => 48
  | 41 => 22
  | 42 => 52
  | 43 => 54
  | 44 => 19
  | 45 => 51
  | 46 => 53
  | 47 => 55
  | 48 => 40
  | 49 => 13
  | 50 => 14
  | 51 => 45
  | 52 => 42
  | 53 => 46
  | 54 => 43
  | 55 => 47
  | 72 => 80
  | 73 => 84
  | 74 => 81
  | 75 => 85
  | 76 => 82
  | 77 => 113
  | 78 => 114
  | 79 => 87
  | 80 => 72
  | 81 => 74
  | 82 => 76
  | 83 => 108
  | 84 => 73
  | 85 => 75
  | 86 => 105
  | 87 => 79
  | 104 => 112
  | 105 => 86
  | 106 => 116
  | 107 => 118
  | 108 => 83
  | 109 => 115
  | 110 => 117
  | 111 => 119
  | 112 => 104
  | 113 => 77
  | 114 => 78
  | 115 => 109
  | 116 => 106
  | 117 => 110
  | 118 => 107
  | 119 => 111
  | _ => x

theorem involution : ∀ x, matchMask (matchMask x) = x := by
  decide +kernel

theorem equal : ∀ x, profile G x = profile H (matchMask x) := by
  decide +kernel

#print axioms different
#print axioms involution
#print axioms equal
end Seven180
