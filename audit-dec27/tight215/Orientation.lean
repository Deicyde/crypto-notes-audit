import Std

/-!
A three-vertex test of Note 215, Theorem 1.1. The bundles ab, ac,
bc have sizes m, 1 and m-1. The counts x, y, z give the number
of forward copies. Each cut has a singleton side, so testing
both directions of every cut just checks the three outdegrees.
-/
namespace Tight215

def Matches (m a b c x y z : Nat) : Prop :=
  x ≤ m ∧ y ≤ 1 ∧ z ≤ m-1 ∧
  (x+y) % m = a ∧ (m-x+z) % m = b ∧ (1-y+(m-1-z)) % m = c

def Strong (m x y z : Nat) : Prop :=
  0 < x+y ∧ x+y < m+1 ∧ 0 < m-x+z ∧ m-x+z < 2*m-1 ∧
  0 < 1-y+(m-1-z) ∧ 1-y+(m-1-z) < m

theorem residue {m x a : Nat} (lim : x < 2*m) (small : a < m) :
    x % m = a ↔ x = a ∨ x = a+m := by
  by_cases h : x < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ x), Nat.mod_eq_of_lt (by omega : x-m < m)]
    omega

theorem compatible {m a b c : Nat} (ha : a < m) (hb : b < m) (hc : c < m) :
    (a+b+c) % m = 0 ↔ a+b+c = 0 ∨ a+b+c = m ∨ a+b+c = 2*m := by
  by_cases h : a+b+c < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ a+b+c),
        residue (by omega : a+b+c-m < 2*m) (by omega : 0 < m)]
    omega

theorem realization {m a b c : Nat} (two : 2 ≤ m)
    (ha : a < m) (hb : b < m) (hc : c < m) (total : (a+b+c) % m = 0) :
    ∃ x y z, Matches m a b c x y z ∧ (c ≠ 0 → Strong m x y z) := by
  have sums := (compatible ha hb hc).mp total
  by_cases zero : c = 0
  · refine ⟨a,0,0,?_,fun h => (h zero).elim⟩
    unfold Matches
    rw [residue (by omega) ha, residue (by omega) hb, residue (by omega) hc]
    omega
  · let x := if a = 0 then m else a
    have hx : (x = a ∨ x = a+m) ∧ 1 ≤ x ∧ x ≤ m := by unfold x; split <;> omega
    refine ⟨x,0,m-c,?_,?_⟩
    · unfold Matches
      rw [residue (by omega) ha, residue (by omega) hb, residue (by omega) hc]
      omega
    · unfold Strong
      omega

theorem classification {m a b c : Nat} (two : 2 ≤ m)
    (ha : a < m) (hb : b < m) (hc : c < m) (total : (a+b+c) % m = 0) :
    (∃ x y z, Matches m a b c x y z ∧ Strong m x y z) ↔ c ≠ 0 := by
  constructor
  · rintro ⟨x,y,z,⟨_,_,_,_,_,last⟩,⟨_,_,_,_,pos,lt⟩⟩
    rw [Nat.mod_eq_of_lt lt] at last
    omega
  · intro ne
    obtain ⟨x,y,z,ok,good⟩ := realization two ha hb hc total
    exact ⟨x,y,z,ok,good ne⟩

#print axioms residue
#print axioms compatible
#print axioms realization
#print axioms classification
end Tight215
