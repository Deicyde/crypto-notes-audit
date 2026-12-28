
/-! A test for the original total-degree predicate on a table of values.
The low bit is the first coordinate. A bound k is strict in test. -/
namespace Rank208
open FourierGrowth

abbrev Bits (n : ℕ) := Fin n → Bool

def mask : (n : ℕ) → Bits n → ℕ
  | 0, _ => 0
  | n+1, x => 2 * mask n (Fin.tail x) + (x 0).toNat

def point (n i : ℕ) : Bits n := fun j => i.testBit j.val

theorem point_mask (n : ℕ) (x : Bits n) : point n (mask n x) = x := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · cases h : x 0 <;> simp [mask,point,h,Nat.testBit_zero]
    · have e := congrFun (ih (Fin.tail x)) j
      simp only [point,Fin.tail] at e
      simp only [point, Fin.val_succ, mask, Nat.testBit_succ]
      rw [show (2 * mask n (Fin.tail x) + (x 0).toNat) / 2 = mask n (Fin.tail x) by
        cases x 0 <;> simp; omega]
      exact e

theorem mask_lt (n : ℕ) (x : Bits n) : mask n x < 2^n := by
  induction n with
  | zero => decide +revert
  | succ n ih =>
    have := ih (Fin.tail x)
    rw [mask,pow_succ]
    cases x 0 <;> simp <;> omega

variable {K : Type} [CommRing K] {n d : ℕ}

def cut (b : Bool) (f : Bits (n+1) → K) (x : Bits n) := f (Fin.cons b x)
def diff (f : Bits (n+1) → K) (x : Bits n) := cut true f x - cut false f x

theorem fixed (f : Bits (n+1) → K) (h : HasCubeDegreeLE f d) (b : Bool) :
    HasCubeDegreeLE (cut b f) d := by
  refine h.comp_affine (g := fun x => Fin.cons b x) ?_
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [cubePoint,Fin.cons_zero]
    exact .const _
  · simp only [cubePoint,Fin.cons_succ]
    exact hasCubeDegreeLE_bit _

theorem lower (f : Bits (n+1) → K) (h : HasCubeDegreeLE f d) :
    ∀ t, d ≤ t+1 → HasCubeDegreeLE (diff f) t := by
  induction h using HasDegreeLEIn.induction with
  | const a d => intro _ _; exact HasDegreeLEIn.const (a - a)
  | add f g d _ _ ih ig =>
    intro t ht
    apply ((ih t ht).add (ig t ht)).congr
    intro x
    simp only [diff,cut]
    abel
  | mul_coord f d i hf ih =>
    intro t ht
    refine Fin.cases ?_ (fun j => ?_) i
    · apply ((fixed f hf true).mono (show d ≤ t by omega)).congr
      intro x
      simp [diff,cut,cubePoint]
    · by_cases H : d = 0
      · subst d
        obtain ⟨a,ha⟩ := hasDegreeLEIn_zero_iff.mp hf
        refine (HasDegreeLEIn.const 0).congr fun x => ?_
        simp [diff,cut,cubePoint,ha]
      · apply (((ih (d-1) (by omega)).mul (hasCubeDegreeLE_bit j)).mono (show d-1+1 ≤ t by omega)).congr
        intro x
        simp [diff,cut,cubePoint]
        split <;> simp

theorem join (f : Bits (n+1) → K) (h : HasCubeDegreeLE (cut false f) (d+1))
    (hd : HasCubeDegreeLE (diff f) d) : HasCubeDegreeLE f (d+1) := by
  have tail (i : Fin n) : HasCubeDegreeLE (fun x : Bits (n+1) => (cubePoint (Fin.tail x) i : K)) 1 :=
    hasCubeDegreeLE_bit i.succ
  apply ((h.comp_affine (g := Fin.tail) tail).add
    ((hd.comp_affine (g := Fin.tail) tail).mul (hasCubeDegreeLE_bit 0))).congr
  intro x
  cases b : x 0
  · simp only [Bool.false_eq_true,ite_false,mul_zero,add_zero,cut]
    rw [← b,Fin.cons_self_tail]
  · simp only [ite_true,mul_one,diff,cut,add_sub_cancel]
    rw [← b,Fin.cons_self_tail]

def test {R : Type} [Zero R] [Sub R] : ℕ → ℕ → (ℕ → R) → Prop
  | 0, 0, f => f 0 = 0
  | 0, _+1, _ => True
  | n+1, 0, f => test n 0 (fun i => f (2*i)) ∧ test n 0 (fun i => f (2*i+1))
  | n+1, d+1, f => test n (d+1) (fun i => f (2*i)) ∧ test n d (fun i => f (2*i+1) - f (2*i))

theorem zero_iff (f : ℕ → K) :
    test n 0 f ↔ ∀ x : Bits n, f (mask n x) = 0 := by
  induction n generalizing f with
  | zero => simp [test,mask,Bits]
  | succ n ih =>
    rw [test,ih,ih]
    constructor
    · rintro ⟨a,b⟩ x
      rw [mask]
      cases x 0
      · exact a (Fin.tail x)
      · exact b (Fin.tail x)
    · intro h
      exact ⟨fun x => by simpa [mask] using h (Fin.cons false x),
        fun x => by simpa [mask] using h (Fin.cons true x)⟩

theorem degree_iff (f : ℕ → K) :
    HasCubeDegreeLE (fun x => f (mask n x)) d ↔ test n (d+1) f := by
  induction n generalizing f d with
  | zero =>
    rw [test,iff_true]
    exact HasDegreeLEIn.const (f 0)
  | succ n ih =>
    rw [test,← ih]
    change HasCubeDegreeLE _ d ↔ HasCubeDegreeLE (cut false (fun x => f (mask (n+1) x))) d ∧ _
    cases d with
    | zero =>
      rw [zero_iff]
      constructor
      · intro h
        refine ⟨fixed _ h false,fun x => ?_⟩
        obtain ⟨a,ha⟩ := hasDegreeLEIn_zero_iff.mp h
        have hh := sub_eq_zero.mpr ((ha (Fin.cons true x)).trans (ha (Fin.cons false x)).symm)
        simpa [mask] using hh
      · rintro ⟨h,hz⟩
        obtain ⟨a,ha⟩ := hasDegreeLEIn_zero_iff.mp h
        refine ⟨MvPolynomial.C a,by simp,fun x => ?_⟩
        rw [MvPolynomial.eval_C]
        change f (2 * mask n (Fin.tail x) + (x 0).toNat) = a
        cases x 0
        · exact ha (Fin.tail x)
        · exact (sub_eq_zero.mp (hz (Fin.tail x))).trans (ha (Fin.tail x))
    | succ d =>
      rw [← ih]
      exact ⟨fun h => ⟨fixed _ h false,lower _ h d le_rfl⟩,fun h => join _ h.1 h.2⟩

#print axioms point_mask
#print axioms mask_lt
#print axioms fixed
#print axioms lower
#print axioms join
#print axioms zero_iff
#print axioms degree_iff
end Rank208
