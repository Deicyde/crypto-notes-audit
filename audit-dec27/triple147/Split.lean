import Cube

namespace Triple147
open Axis
variable {ι : Type}

def count (V : List ι) (P : ι → Axis) (j : Axis) := (V.filter fun i => decide (P i = j)).length

theorem cons_count (V : List ι) (P : ι → Axis) (j : Axis) (x : ι) :
    count (x :: V) P j = count V P j + if P x = j then 1 else 0 := by
  by_cases h : P x = j <;> simp [count,List.filter,h]

theorem total (V : List ι) (P : ι → Axis) :
    count V P a + count V P b + count V P c + count V P d = V.length := by
  induction V with
  | nil => rfl
  | cons i V ih =>
    simp only [cons_count,List.length_cons]
    cases P i <;> simp only [↓reduceIte, reduceCtorEq] <;> omega

theorem move {V : List ι} (nd : V.Nodup) (P : ι → Axis) (s t : Axis) (n : Nat)
    (enough : n ≤ count V P s) :
    ∃ Q : ι → Axis, (∀ i, Q i = P i ∨ (P i = s ∧ Q i = t)) ∧
      ∀ j, count V Q j + (if s = j then n else 0) = count V P j + if t = j then n else 0 := by
  classical
  induction V generalizing n with
  | nil =>
    have : n = 0 := Nat.eq_zero_of_le_zero enough
    exact ⟨P,fun i => .inl rfl,fun j => by simp [this]⟩
  | cons x V ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    cases n with
    | zero => exact ⟨P,fun i => .inl rfl,fun j => by simp⟩
    | succ n =>
      rw [cons_count] at enough
      by_cases h : P x = s
      · obtain ⟨Q,ok,ns⟩ := ih nd' n (by simp [h] at enough; exact enough)
        let R := fun i => if i = x then t else Q i
        have eq (j) : count V R j = count V Q j := by
          unfold count
          congr 1
          apply List.filter_congr
          intro i hi
          have ne : i ≠ x := fun e => fresh (e ▸ hi)
          simp [R,ne]
        refine ⟨R,?_,?_⟩
        · intro i
          by_cases hi : i = x
          · exact .inr ⟨hi ▸ h, by simp [R,hi]⟩
          · simpa [R,hi] using ok i
        · intro j
          rw [cons_count,cons_count,eq,h, show R x = t by simp [R]]
          specialize ns j
          split <;> split <;> simp_all only [↓reduceIte] <;> omega
      · obtain ⟨Q,ok,ns⟩ := ih nd' (n+1) (by simpa [h] using enough)
        have same : Q x = P x := (ok x).resolve_right fun z => h z.1
        refine ⟨Q,ok,fun j => ?_⟩
        rw [cons_count,cons_count,same]
        specialize ns j
        omega

def Large (V : List ι) (P : ι → Axis) (k : Nat) := ∀ j, k ≤ count V P j

theorem twoParts {V : List ι} (nd : V.Nodup) (P : ι → Axis) {k : Nat}
    (size : 4*k ≤ V.length) (ha : k ≤ count V P a) (hb : k ≤ count V P b) :
    ∃ Q, Large V Q k ∧ ∀ i, (Q i = a → P i = a) ∧ (Q i = b → P i = b) := by
  obtain ⟨R,re,cr⟩ := move nd P a d (count V P a - k) (by omega)
  obtain ⟨S,se,cs⟩ := move nd R b d (count V R b - k) (by omega)
  have ra := cr a
  have rb := cr b
  have sa := cs a
  have sb := cs b
  simp at ra rb sa sb
  have eq := total V S
  obtain ⟨T,te,ct⟩ := move nd S c d (count V S c) (by omega)
  have ta := ct a
  have tb := ct b
  have tc := ct c
  have td := ct d
  simp at ta tb tc td
  obtain ⟨Q,qe,cq⟩ := move nd T d c k (by omega)
  refine ⟨Q,?_,?_⟩
  · intro j
    have hj := cq j
    cases j <;> simp at hj <;> omega
  · intro i
    have hr := re i
    have hs := se i
    have ht := te i
    have hq := qe i
    grind

theorem onePart {V : List ι} (nd : V.Nodup) (P : ι → Axis) {k : Nat}
    (size : 4*k ≤ V.length) (hb : count V P b < k) (hc : count V P c < k) (hd : count V P d < k) :
    ∃ Q, Large V Q k ∧ ∀ i, P i = a ∨ P i = Q i := by
  have eq := total V P
  obtain ⟨R,re,cr⟩ := move nd P a b (k - count V P b) (by omega)
  have ra := cr a
  have rb := cr b
  have rc := cr c
  have rd := cr d
  simp at ra rb rc rd
  obtain ⟨S,se,cs⟩ := move nd R a c (k - count V R c) (by omega)
  have sa := cs a
  have sb := cs b
  have sc := cs c
  have sd := cs d
  simp at sa sb sc sd
  obtain ⟨Q,qe,cq⟩ := move nd S a d (k - count V S d) (by omega)
  refine ⟨Q,?_,?_⟩
  · intro j
    have hj := cq j
    cases j <;> simp at hj <;> omega
  · intro i
    have hr := re i
    have hs := se i
    have hq := qe i
    grind

#print axioms move
#print axioms total
#print axioms twoParts
#print axioms onePart
end Triple147
