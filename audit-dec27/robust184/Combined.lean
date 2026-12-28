import Ratios
import Incidence
import Bounds
/-!
The interface to the low-degree distance estimate is stated explicitly.
Only nonidentities of the indicated forms need a bound on their zero sets.
-/
namespace Robust184
variable {X K : Type} [Lean.Grind.Field K]

def Small (xs : List X) (q : Nat) (E : X → Prop) : Prop :=
  ∀ w : X → Nat, (∀ x, w x ≤ 1) → (∀ x, w x ≠ 0 → E x) →
    q * (xs.map w).sum ≤ 4*xs.length

theorem small_empty (xs : List X) (q : Nat) : Small xs q (fun _ => False) := by
  intro w _ h
  have zero : ∀ x, w x = 0 := fun x => Classical.byContradiction (h x)
  have sm : (xs.map w).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.sum_cons,zero,ih,Nat.zero_add]
  rw [sm,Nat.mul_zero]
  exact Nat.zero_le _

namespace Slice
variable (d : Slice X K)

def regular (x : X) := d.alpha x d.c ≠ 0 ∧ d.alpha x d.b ≠ 0 ∧ d.F x d.c ≠ 0

def relates (s x : X) := d.regular s ∧ d.a s ≠ 0 ∧ d.regular x ∧ d.a x ≠ 0 ∧ d.same x s

def choices (s : X) (R S : X → K) : Prop :=
  (R = (fun x => d.P s d.c * d.F x d.c) ∧ S = (fun x => d.Q s d.c * d.alpha x d.c)) ∨
  (R = (fun _ => d.P s d.c) ∧ S = (fun _ => d.Q s d.c))

structure Distance (xs : List X) (q : Nat) : Prop where
  row : ∀ x, (¬∀ y, d.Q x y = 0) → Small xs q (fun y => d.Q x y = 0)
  pair : ∀ x s, ¬d.same x s → Small xs q (fun y => d.P x y * d.Q s y = d.Q x y * d.P s y)
  cross : ∀ s y R S, d.choices s R S → (¬∀ x, d.Cross s R S x y) →
    Small xs q (fun x => d.Cross s R S x y)
  common : ∀ s, d.P s d.c ≠ 0 → ∃ y, d.P s y ≠ 0 ∧ d.alpha d.b y ≠ 0 ∧ d.alpha d.c y ≠ 0

theorem few_relatives {xs : List X} {q : Nat} (dist : d.Distance xs q) (s : X) :
    Small xs q (d.relates s) := by
  intro w hw sub
  by_cases live : d.regular s ∧ d.a s ≠ 0
  · obtain ⟨⟨uc,ub,v⟩,a⟩ := live
    have pc : d.P s d.c ≠ 0 := by unfold P; grind
    have pb : d.P s d.b ≠ 0 := by unfold P; grind
    have qc : d.Q s d.c ≠ 0 := by rwa [d.at_c]
    obtain ⟨y,py,ab,ac⟩ := dist.common s pc
    obtain ⟨z,R,S,choice,pass,fail⟩ := d.separator pc pb qc py ab ac
    exact dist.cross s z R S choice fail w hw fun x hx =>
      pass x (sub x hx).2.2.1.1 (sub x hx).2.2.2.2
  · exact small_empty xs q w hw fun x hx => live ⟨(sub x hx).1,(sub x hx).2.1⟩

theorem few_joint {xs : List X} {q : Nat} (dist : d.Distance xs q)
    (v : X → K) (s x : X) (notRel : ¬d.relates s x) :
    Small xs q (fun y =>
      (d.regular s ∧ d.P s y * v y = d.Q s y) ∧
      (d.regular x ∧ d.P x y * v y = d.Q x y)) := by
  intro w hw sub
  by_cases nz : ∃ y, w y ≠ 0
  · obtain ⟨y,hy⟩ := nz
    have rs := (sub y hy).1.1
    have rx := (sub y hy).2.1
    by_cases az : d.a s = 0
    · have ne : ¬∀ z, d.Q s z = 0 := fun h => rs.2.2 ((d.at_c s).symm.trans (h d.c))
      apply dist.row s ne w hw
      intro z hz
      have h := (sub z hz).1.2
      rw [P,az] at h
      grind
    by_cases bz : d.a x = 0
    · have ne : ¬∀ z, d.Q x z = 0 := fun h => rx.2.2 ((d.at_c x).symm.trans (h d.c))
      apply dist.row x ne w hw
      intro z hz
      have h := (sub z hz).2.2
      rw [P,bz] at h
      grind
    exact dist.pair x s (fun h => notRel ⟨rs,az,rx,bz,h⟩) w hw fun z hz =>
      d.common_column (sub z hz).2.2 (sub z hz).1.2
  · exact small_empty xs q w hw fun y hy => nz ⟨y,hy⟩

/-- Every row and column has the same sampling domain. A success is
agreement on a retained row. The values a(x), v(y) are arbitrary. -/
theorem slice_bound {xs : List X} {l : Nat} (pos : 1 ≤ l) (dist : d.Distance xs (l^2))
    (v : X → K) (hit : X → X → Bool)
    (correct : ∀ x y, hit x y = true → d.regular x ∧ d.P x y * v y = d.Q x y) :
    l^2 * successes xs xs hit ≤ (2*l+3)*xs.length^2 := by
  classical
  let rel := fun s x => decide (d.relates s x)
  apply root_bound l xs.length _ pos
  apply incidence_count xs xs hit rel _ _ rfl rfl
  · intro s _
    apply d.few_relatives dist s (fun x => (rel s x).toNat)
    · intro x
      cases rel s x <;> decide
    · intro x
      simp [rel]
  · intro s _ x _ no
    have ne : ¬d.relates s x := by simpa [rel] using no
    apply d.few_joint dist v s x ne (fun y => (hit s y).toNat * (hit x y).toNat)
    · intro y
      cases hit s y <;> cases hit x y <;> decide
    · intro y hh
      have ts : hit s y = true := by cases h : hit s y <;> simp_all
      have tx : hit x y = true := by cases h : hit x y <;> simp_all
      exact ⟨correct s y ts, correct x y tx⟩

#print axioms small_empty
#print axioms few_relatives
#print axioms few_joint
#print axioms slice_bound
end Slice
end Robust184
