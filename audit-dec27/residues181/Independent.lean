import Std

/-! Each requested coordinate has modulus twice a distinct odd number.
    These exchanges are available and independent in the family in the report. -/
namespace Independent181
variable {r : Nat}
def key (i : Fin r) := 2 * i.val + 1
def period (i : Fin r) := 2 * key i

theorem unique (k : Nat) (j : Fin r) :
    (∃ e : Nat, period j = 2^(e+1)*k) ↔ k = key j := by
  constructor
  · rintro ⟨e,h⟩
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have eq := Nat.mul_left_cancel (by decide : 0 < 2) h
    cases e with
    | zero => simpa using eq.symm
    | succ e =>
      rw [Nat.pow_succ',Nat.mul_assoc] at eq
      unfold key at eq
      omega
  · rintro rfl
    exact ⟨0,rfl⟩

open Classical in
noncomputable def turn (k m : Nat) : Nat := if ∃ e : Nat, m = 2^(e+1)*k then m/2 else 0

theorem channel (i j : Fin r) : turn (key i) (period j) = if i = j then key j else 0 := by
  have inj : key i = key j ↔ i = j := by unfold key; omega
  have half : period j / 2 = key j := by unfold period; omega
  unfold turn
  simp only [unique,inj,half]

def selected (u : Fin r → Bool) (l : List (Fin r)) := (l.filter u).map key

theorem sum (u : Fin r → Bool) (j : Fin r) (l : List (Fin r)) (h : l.Nodup) :
    ((selected u l).map (fun k => turn k (period j))).sum =
    if j ∈ l ∧ u j then key j else 0 := by
  induction l with
  | nil => simp [selected]
  | cons i l ih =>
    have pair := List.nodup_cons.mp h
    unfold selected at *
    simp only [List.filter_cons,List.mem_cons]
    cases choose : u i <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons,ih pair.2,channel]
    · by_cases e : i = j
      · subst i; simp [choose]
      · simp [Ne.symm e]
    · by_cases e : i = j
      · subst i; simp [choose,pair.1]
      · simp [e,Ne.symm e]

def answer (u : Fin r → Bool) (j : Fin r) := if u j then key j else 0

theorem simultaneous (u : Fin r → Bool) :
    ∃ l : List Nat, (∀ k ∈ l, ∃ i : Fin r, k = key i) ∧
      ∀ j : Fin r, ((l.map (fun k => turn k (period j))).sum) % period j = answer u j := by
  refine ⟨selected u (List.finRange r),?_,fun j => ?_⟩
  · intro k hk
    obtain ⟨i,_,e⟩ := List.mem_map.mp hk
    exact ⟨i,e.symm⟩
  rw [sum u j _ (List.nodup_finRange r)]
  simp only [List.mem_finRange,true_and,answer]
  apply Nat.mod_eq_of_lt
  unfold period key
  split <;> omega

def printList (u : Fin r → Bool) : List Nat :=
  (List.range (4*r)).map (fun m => if h : m/4 < r then
    if m % 4 = 2 then answer u ⟨m/4,h⟩ else 0 else 0)

theorem reaches (u : Fin r → Bool) (j : Fin r) : period j < (printList u).length := by
  simp only [printList,List.length_map,List.length_range,period,key]
  omega

theorem reading (u : Fin r → Bool) (j : Fin r) :
    (printList u).getD (period j) 0 = answer u j := by
  have small : period j < 4*r := by unfold period key; omega
  have div : period j / 4 = j.val := by unfold period key; omega
  have rem : period j % 4 = 2 := by unfold period key; omega
  simp [printList,List.getD_eq_getElem?_getD,List.getElem?_range small,div,rem,j.isLt]

theorem different {u v : Fin r → Bool} (e : printList u = printList v) : u = v := by
  funext j
  have h := (reading u j).symm.trans (e ▸ reading v j)
  unfold answer key at h
  cases a : u j <;> cases b : v j <;> simp [a,b] at h ⊢

theorem every (j : Fin r) :
    (printList (fun _ : Fin r => true)).getD (period j) 0 % period j ≠ 0 := by
  rw [reading]
  simp only [answer,↓reduceIte,period,key]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

#print axioms unique
#print axioms channel
#print axioms sum
#print axioms simultaneous
#print axioms reaches
#print axioms reading
#print axioms different
#print axioms every
end Independent181
