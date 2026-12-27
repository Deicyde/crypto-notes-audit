import Same
import Cutoff

namespace RangeAvoidance.Stack

variable {m : Nat}

/-- Boolean form of the table-entry test, with the index already bounded. -/
noncomputable def entryAt (index : Fin (2^m) → Bits m) (Y : Bits (2^m)) (x : Bits m) : Bool :=
  by classical exact decide (∃ i, index i = x ∧ Y i = true)

theorem entry_recovers (index : Fin (2^m) → Bits m)
    (inj : ∀ i j, index i = index j → i = j) (Y : Bits (2^m)) (i : Fin (2^m)) :
    entryAt index Y (index i) = Y i := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [entryAt,decide_eq_true_iff]
  constructor
  · rintro ⟨j,h,e⟩
    exact inj j i h ▸ e
  · exact fun h => ⟨i,rfl,h⟩

/-- Interface to the source's digit and index lemmas. D ranges over ordinary natural numbers. -/
structure Encoding (m : Nat) where
  index : Fin (2^m) → Bits m
  inj : ∀ i j, index i = index j → i = j
  digits : Nat → Nat → Nat → List Nat
  pack : ∀ b, 1 < b → ∀ (high n : Nat) (l : List Nat), l.length ≤ n → (∀ d ∈ l, d < b) →
    ∃ D k : Nat, D / b^n = high ∧ digits b n D = l ++ List.replicate k 0

def decoded (E : Encoding m) (A : Oracle) (D : Nat) (i : Fin (2^m)) : Bool :=
  let s := budget m
  result A (E.digits 20 (4*s+1) D) (E.digits (m+s+2) (s+1) (D/20^(4*s+1))) (List.ofFn (E.index i))

/-- Absence from the complete bit-indexed image gives absence for every legal pair
of digit lists. Invalid programs are deliberately included. -/
theorem of_missing (E : Encoding m) (large : 160001 ≤ m) (Y : Oracle → Bits (2^m))
    (miss : ∀ A D, D < 2^(2^m-1) → decoded E A D ≠ Y A) :
    Outside (fun A => entryAt E.index (Y A)) (budget m) := by
  intro A p a hp valid ha small
  let s := budget m
  obtain ⟨high,r,zero,addr⟩ := E.pack (m+s+2) (by omega) 0 (s+1) a ha small
  obtain ⟨D,k,div,prog⟩ := E.pack 20 (by decide) high (4*s+1) p hp valid
  have upper : high < (m+s+2)^(s+1) := Nat.lt_of_div_eq_zero (Nat.pow_pos (by omega)) zero
  have lt : D < Descriptions.count m s := by
    apply (Nat.div_lt_iff_lt_mul (show 0 < 20^(4*s+1) from Nat.pow_pos (by decide))).mp
    exact div ▸ upper
  have fit : D < 2^(2^m-1) := Nat.lt_of_lt_of_le lt (Descriptions.fits large rfl)
  refine ⟨k,r,?_⟩
  intro eq
  apply miss A D fit
  funext i
  have h := congrFun eq (E.index i)
  dsimp only at h
  rw [entry_recovers _ E.inj] at h
  unfold decoded
  dsimp only
  rw [show budget m = s from rfl,prog,div,addr]
  exact h.symm

/-- The same oracle works for every missing-table choice. -/
theorem prediction_in_image (E : ∀ m, Encoding m)
    (P : (m : Nat) → (Table m → Prop) → Bits (budget m-m) → Table m) :
    ∃ B : Oracle, ∀ m, 160001 ≤ m → ∀ i, ∃ D < 2^(2^m-1),
      decoded (E m) B D = fun j => P m (fun g => InOracleSize B g (budget m)) i ((E m).index j) := by
  let pred : Predictor := fun m A => P m (fun g => InOracleSize A g (budget m))
  have hp : Local pred 160001 := by
    intro m hm A B same
    have := enough (m := m) (by omega)
    have eq : (fun g : Table m => InOracleSize A g (budget m)) =
        (fun g => InOracleSize B g (budget m)) :=
      funext fun g => propext (invariant (fun w hw => same w (by omega)) g)
    exact congrArg (P m) eq
  obtain ⟨B,writes⟩ := record_all (by decide) hp
  refine ⟨B,?_⟩
  intro m hm i
  have := enough (m := m) (by omega)
  let s := budget m
  let z := 2*s
  obtain ⟨hp',hv,ha,hi⟩ := short i m z s (by unfold s; omega) (by unfold z s; omega)
  obtain ⟨high,r,zero,addr⟩ := (E m).pack (m+s+2) (by omega) 0 (s+1) _ ha hi
  obtain ⟨D,k,div,prog⟩ := (E m).pack 20 (by decide) high (4*s+1) _ hp' hv
  have upper : high < (m+s+2)^(s+1) := Nat.lt_of_div_eq_zero (Nat.pow_pos (by omega)) zero
  have lt : D < Descriptions.count m s := by
    apply (Nat.div_lt_iff_lt_mul (show 0 < 20^(4*s+1) from Nat.pow_pos (by decide))).mp
    exact div ▸ upper
  have fit : D < 2^(2^m-1) := Nat.lt_of_lt_of_le lt (Descriptions.fits hm rfl)
  refine ⟨D,fit,?_⟩
  funext j
  unfold decoded
  dsimp only
  rw [show budget m = s from rfl,prog,div,addr,lookup]
  exact writes m hm i ((E m).index j)

/-- One oracle has a decoded table outside the entire size class at every large length.
The sole availability premise follows from the source lower bound, or by counting. -/
theorem strict_image (E : ∀ m, Encoding m)
    (available : ∀ (A : Oracle) m, 160001 ≤ m →
      ∃ Y : Bits (2^m), ¬InOracleSize A (entryAt (E m).index Y) (budget m)) :
    ∃ B : Oracle, ∀ m, 160001 ≤ m → ∃ D < 2^(2^m-1),
      ¬InOracleSize B (entryAt (E m).index (decoded (E m) B D)) (budget m) := by
  classical
  let chooseY (m : Nat) (C : Table m → Prop) :=
    if h : ∃ Y : Bits (2^m), ¬C (entryAt (E m).index Y) then Classical.choose h else fun _ => false
  let P (m : Nat) (C : Table m → Prop) (_ : Bits (budget m-m)) :=
    entryAt (E m).index (chooseY m C)
  obtain ⟨B,inside⟩ := prediction_in_image E P
  refine ⟨B,?_⟩
  intro m hm
  let C : Table m → Prop := fun g => InOracleSize B g (budget m)
  obtain ⟨D,fit,e⟩ := inside m hm (fun _ => false)
  have eq : decoded (E m) B D = chooseY m C := by
    funext j
    exact (congrFun e j).trans (entry_recovers _ (E m).inj _ j)
  refine ⟨D,fit,?_⟩
  rw [eq]
  have ex : ∃ Y : Bits (2^m), ¬C (entryAt (E m).index Y) := available B m hm
  have pick : chooseY m C = Classical.choose ex := by simp [chooseY,ex]
  rw [pick]
  exact Classical.choose_spec ex

#print axioms entry_recovers
#print axioms of_missing
#print axioms prediction_in_image
#print axioms strict_image
end RangeAvoidance.Stack
