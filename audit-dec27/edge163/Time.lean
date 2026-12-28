import Lower
import Space

namespace SatTimeSpace.Edge
open RAM

theorem loop (x : List Bool) (m : ℕ) (inside : m ≤ x.length)
    (clear : ∀ i ≥ m, x[i]? ≠ some true)
    (t : ℕ) (r : ℕ → ℕ) (atTest : run scan x 0 t = ⟨2,r⟩) (count : r 0 = m) (one : r 1 = 1) :
    ∃ u ≤ t + 4*m + 1, scan[(run scan x 0 u).pc]? = some (.halt (bitOr x)) := by
  induction m generalizing t r with
  | zero =>
    have no : true ∉ x := fun h =>
      let ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
      clear i (Nat.zero_le i) hi
    have done : run scan x 0 (t+1) = ⟨7,r⟩ := by
      rw [run, atTest]
      change (⟨if r 0 = 0 then 7 else 3,r⟩ : Config) = _
      rw [ite_eq_left count]
    refine ⟨t+1, by omega, ?_⟩
    rw [done, show bitOr x = false by simp [bitOr,no]]
    rfl
  | succ m ih =>
    have a : run scan x 0 (t+1) = ⟨3,r⟩ := by
      rw [run, atTest]
      change (⟨if r 0 = 0 then 7 else 3,r⟩ : Config) = _
      rw [ite_eq_right (by omega)]
    let d := Function.update r 0 m
    have b : run scan x 0 (t+2) = ⟨4,d⟩ := by
      rw [run,a]
      change (⟨4, Function.update r 0 (r 0 - r 1)⟩ : Config) = _
      rw [count,one,Nat.add_sub_cancel]
    have mlt : m < x.length := inside
    let v := x[m]
    have bit : x[m]? = some v := List.getElem?_eq_getElem mlt
    let z := Function.update d 2 v.toNat
    have c : run scan x 0 (t+3) = ⟨5,z⟩ := by
      rw [run,b]
      change (⟨5,Function.update d 2 (x[d 0]?.elim 2 Bool.toNat)⟩ : Config) = _
      rw [show d 0 = m from Function.update_self ..,bit]
      rfl
    have j : run scan x 0 (t+4) = ⟨if v = false then 2 else 6,z⟩ := by
      rw [run,c]
      change (⟨if z 2 = 0 then 2 else 6,z⟩ : Config) = _
      rw [show z 2 = v.toNat from Function.update_self ..]
      cases v <;> rfl
    cases eq : v with
    | true =>
      have yes : true ∈ x := List.mem_of_getElem? (bit.trans (congrArg some eq))
      rw [eq] at j
      refine ⟨t+4, by omega, ?_⟩
      rw [j, show bitOr x = true by simp [bitOr,yes]]
      rfl
    | false =>
      have next : ∀ i ≥ m, x[i]? ≠ some true := by
        intro i hi
        by_cases e : i = m
        · rw [e,bit,eq]; decide
        · exact clear i (by omega)
      have back : run scan x 0 (t+4) = ⟨2,z⟩ := by rw [j, eq]; rfl
      obtain ⟨u,hu,done⟩ := ih (by omega) next (t+4) z back (by simp [z,d]) (by simp [z,d,one])
      exact ⟨u,by omega,done⟩

theorem correct (x : List Bool) {T s : ℕ} (time : 4*x.length+3 ≤ T) (cells : 3 ≤ s) (bits : x.length+2 < 2^s) :
    RAM.Answers scan x (bitOr x) T s := by
  let r := Function.update (Function.update (Config.initial 0).reg 0 x.length) 1 1
  have init : run scan x 0 2 = ⟨2,r⟩ := rfl
  have nil : ∀ i ≥ x.length, x[i]? ≠ some true := by
    intro i hi
    rw [List.getElem?_eq_none hi]
    decide
  obtain ⟨u,hu,h⟩ := loop x x.length le_rfl nil 2 r init (by simp [r]) (by simp [r])
  refine ⟨?_, fun t _ => space x cells bits t⟩
  rwa [later h (show u ≤ T by omega)]

#print axioms loop
#print axioms correct
end SatTimeSpace.Edge
