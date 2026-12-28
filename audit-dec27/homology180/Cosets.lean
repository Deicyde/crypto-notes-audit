import Lift
import Mathlib.Data.ZMod.Basic

/-! Remove the abstract parametrization. Use the actual binary quotient of
the integral tube coordinates. Values are doubled to keep the character
calculation integral. -/
namespace MappingClasses.Hardness.Audit180
open Finset Sum Edge180
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Bits (ι : Type) := ι × ι → ZMod 2
def reduce (a : ι × ι → ℤ) : Bits ι := fun e => a e
def rep (x : Bits ι) : ι × ι → ℤ := fun e => (x e).val

omit [Fintype ι] [DecidableEq ι] in
theorem section_eq (x : Bits ι) : reduce (rep x) = x := by
  ext e
  simp [reduce, rep]

theorem parity_eq (a b : ι × ι → ℤ) :
    (∀ f, parity (measure a f) = parity (measure b f)) ↔ reduce a = reduce b := by
  have cells (e) : parity (a e) = parity (b e) ↔ reduce a e = reduce b e := by
    rw [reduce, reduce, ZMod.intCast_eq_intCast_iff']
    rw [parity_same]
    norm_num
    constructor
    · rintro ⟨c,hc⟩; omega
    · intro h; exact ⟨(a e - b e)/2, by omega⟩
  constructor
  · exact fun h => funext fun e => (cells e).mp (h (inr e))
  · intro h
    have eq (e) := (cells e).mpr (congrFun h e)
    rintro (v|e)
    · exact same_neck a b eq v
    · exact eq e

theorem eval_add (a b : ι × ι → ℤ) (f : Features ι) :
    measure (a+b) f = measure a f + measure b f := by
  rcases f with v|e
  · exact neck_add a b v
  · rfl

def signs (T : Bits ι ≃+ Bits ι) (f : Features ι) : Sign (Bits ι) where
  val x := parity (measure (rep (T x)) f)
  unit x := by unfold parity; split <;> simp
  add x y := by
    have eq : reduce (rep (T (x+y))) = reduce (rep (T x) + rep (T y)) := by
      rw [section_eq, map_add]
      ext e
      simp [reduce, rep]
    rw [(parity_eq _ _).mpr eq, eval_add, parity_add]

theorem match_iff (T : Bits ι ≃+ Bits ι) (a : ι × ι → ℤ) (x : Bits ι) :
    realizes (signs T) x (measure a) ↔ reduce a = T x := by
  change (∀ f, parity (measure a f) = parity (measure (rep (T x)) f)) ↔ _
  rw [parity_eq, section_eq]

theorem covered (T : Bits ι ≃+ Bits ι) : Parameterizes (signs T) := by
  constructor
  · exact fun a => ⟨T.symm (reduce a), (match_iff ..).mpr (T.apply_symm_apply _).symm⟩
  · exact fun x => ⟨rep (T x), (match_iff ..).mpr (section_eq _)⟩

def coset (D : ι × ι → ℕ) (x : Bits ι) : Set ℤ :=
  {q | ∃ a : ι × ι → ℤ, reduce a = x ∧ 2 * matrixForm D a a = q}

theorem coset_eq (T : Bits ι ≃+ Bits ι) (D : ι × ι → ℕ) (x : Bits ι) :
    values D (signs T) x = coset D (T x) := by
  ext q
  simp only [values, Set.mem_ofPred_eq, match_iff, coset]

theorem exists_minimum (G : GraphCode) (n : ℕ) (x : Bits (Fin n)) :
    ∃ m, IsLeast (coset (graphMatrix G n) x) m := by
  let T := AddEquiv.refl (Bits (Fin n))
  change ∃ m, IsLeast (coset (graphMatrix G n) (T x)) m
  rw [← coset_eq,values_eq]
  obtain ⟨a,r,h⟩ := (small (covered T)).2 x
  exact ⟨_, minimum _ _ (fun f => (positive G n f).le) _ x ⟨measure a,⟨a,rfl⟩,r,h⟩⟩

theorem recover_binary {n : ℕ} (two : 2 ≤ n) {G H : GraphCode} (lg : G.1 ≤ n) (lh : H.1 ≤ n)
    (T : Bits (Fin n) ≃+ Bits (Fin n))
    (same : ∀ x, ∃ m, IsLeast (coset (graphMatrix G n) x) m ∧
      IsLeast (coset (graphMatrix H n) (T x)) m) : Isomorphic G H := by
  apply of_minima two lg lh (covered (AddEquiv.refl _)) (covered T)
  intro x
  rw [coset_eq,coset_eq]
  exact same x

#print axioms section_eq
#print axioms parity_eq
#print axioms eval_add
#print axioms match_iff
#print axioms covered
#print axioms coset_eq
#print axioms exists_minimum
#print axioms recover_binary
end MappingClasses.Hardness.Audit180
