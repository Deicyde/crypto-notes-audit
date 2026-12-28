import List123.Refined

open Finset MvPolynomial
namespace List123.Audit214

variable {K ι σ : Type} [Field K] [Fintype σ]

/-- Every surviving term spends at least m units in U and exactly n overall. -/
def spends (U : Finset σ) (m n : ℕ) (p : MvPolynomial σ K) : Prop :=
  ∀ d, p.coeff d ≠ 0 → m ≤ ∑ i ∈ U, d i ∧ ∑ i, d i = n

theorem one_spends (U : Finset σ) : spends U 0 0 (1 : MvPolynomial σ K) := by
  classical
  intro d hd
  rw [coeff_one] at hd
  split_ifs at hd with e
  · subst d
    simp
  · exact (hd rfl).elim

theorem spends.mul {U : Finset σ} {m n r s : ℕ} {p q : MvPolynomial σ K}
    (hp : spends U m n p) (hq : spends U r s q) :
    spends U (m+r) (n+s) (p*q) := by
  classical
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul p q (mem_support_iff.mpr hd))
  obtain ⟨la,ea⟩ := hp a (mem_support_iff.mp ha)
  obtain ⟨lb,eb⟩ := hq b (mem_support_iff.mp hb)
  simp only [Finsupp.add_apply,sum_add_distrib,ea,eb]
  exact ⟨Nat.add_le_add la lb,trivial⟩

theorem spends.power {U : Finset σ} {m : ℕ} {p : MvPolynomial σ K}
    (hp : spends U m 1 p) (a : ℕ) : spends U (m*a) a (p^a) := by
  induction a with
  | zero => simpa using one_spends (K:=K) U
  | succ a ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul hp

theorem spends_prod {α : Type} (U : Finset σ) (s : Finset α)
    (p : α → MvPolynomial σ K) (m n : α → ℕ)
    (ok : ∀ i, spends U (m i) (n i) (p i)) :
    spends U (∑ i ∈ s, m i) (∑ i ∈ s, n i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_spends (K:=K) U
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,prod_insert hi]
    exact (ok i).mul ih

theorem spot (U : Finset σ) (i : σ) (a : K) (m : ℕ)
    (allow : a ≠ 0 → m ≤ 1 ∧ (m = 1 → i ∈ U)) :
    spends U m 1 (monomial (Finsupp.single i 1) a) := by
  classical
  intro d hd
  rw [coeff_monomial] at hd
  split_ifs at hd with e
  · subst d
    obtain ⟨le,mem⟩ := allow hd
    by_cases eq : m = 1
    · simp [Finsupp.single_apply,mem eq,eq]
    · simp [show m = 0 by omega,Finsupp.single_apply]
  · exact (hd rfl).elim

variable [DecidableEq ι]

def payment (S : Finset ι) (j : ι) := if j ∈ S then 1 else 0

theorem row (A : Matrix ι σ K) (S : Finset ι) (j : ι) :
    spends (occurring A S) (payment S j) 1 (rowForm A j) := by
  intro d hd
  rw [rowForm,Matrix.toMvPolynomial,coeff_sum] at hd
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hd
  exact spot _ i (A j i) _ (fun hn => by
    by_cases hj : j ∈ S
    · exact ⟨by simp [payment,hj],fun _ => mem_occurring.mpr ⟨j,hj,hn⟩⟩
    · simp [payment,hj]) d hi

theorem columns {k : ℕ} (A : Matrix ι σ K) (S : Finset ι) (J : Fin k ↪ ι)
    (I : Fin k ↪ σ) (det : (A.submatrix J I).det ≠ 0) :
    spends (occurring A S) (∑ r, payment S (J r)) k (∏ r, X (I r) : MvPolynomial σ K) := by
  rw [Matrix.det_apply'] at det
  obtain ⟨π,_,term⟩ := exists_ne_zero_of_sum_ne_zero det
  have live (r : Fin k) : A (J (π r)) (I r) ≠ 0 :=
    prod_ne_zero_iff.mp (right_ne_zero_of_mul term) r (mem_univ r)
  have p (r : Fin k) :
      spends (occurring A S) (payment S (J (π r))) 1 (X (I r) : MvPolynomial σ K) := by
    apply spot (a:=(1:K))
    intro _
    by_cases h : J (π r) ∈ S
    · exact ⟨by simp [payment,h],fun _ => mem_occurring.mpr ⟨_,h,live r⟩⟩
    · simp [payment,h]
  have all := spends_prod (occurring A S) univ (fun r => X (I r) : Fin k → MvPolynomial σ K)
    (fun r => payment S (J (π r))) (fun _ => 1) p
  rw [Equiv.sum_comp π (fun r => payment S (J r))] at all
  simpa using all

#print axioms one_spends
#print axioms spends.mul
#print axioms spends.power
#print axioms spends_prod
#print axioms spot
#print axioms row
#print axioms columns
end List123.Audit214

open Finset MvPolynomial
namespace List123.Audit214
variable {K ι σ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- One copy of each selected row moves to the minor. -/
def remCopies (b : ι → ℕ) {k : ℕ} (J : Fin k ↪ ι) (j : ι) :=
  if j ∈ univ.map J then b j - 1 else b j

theorem book (b w : ι → ℕ) (hb : ∀ j, 1 ≤ b j) {k : ℕ} (J : Fin k ↪ ι) :
    (∑ r, w (J r)) + (∑ j, w j * remCopies b J j) = ∑ j, w j * b j := by
  rw [← sum_map _ J w,← sum_ite_mem_eq,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j ∈ univ.map J
  · simp only [remCopies,h,ite_true]
    conv => lhs; lhs; rw [← mul_one (w j)]
    rw [← Nat.mul_add,Nat.add_sub_of_le (hb j)]
  · simp [remCopies,h]

noncomputable def output (A : Matrix ι σ K) (b : ι → ℕ) {k : ℕ} (J : Fin k ↪ ι) (I : Fin k ↪ σ) :=
  (∏ r, X (I r)) * ∏ j, rowForm A j ^ remCopies b J j

theorem account (A : Matrix ι σ K) (b : ι → ℕ) (hb : ∀ j, 1 ≤ b j)
    {k : ℕ} (J : Fin k ↪ ι) (I : Fin k ↪ σ) (det : (A.submatrix J I).det ≠ 0) (S : Finset ι) :
    spends (occurring A S) (∑ j ∈ S, b j) (∑ j, b j) (output A b J I) := by
  have rows := spends_prod (occurring A S) univ (fun j => rowForm A j ^ remCopies b J j)
    (fun j => payment S j * remCopies b J j) (remCopies b J)
    (fun j => (row A S j).power _)
  have h := (columns A S J I det).mul rows
  have m := book b (payment S) hb J
  have n := book b (fun _ => 1) hb J
  simp only [one_mul,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at n
  have paid : (∑ j, payment S j * b j) = ∑ j ∈ S, b j := by
    simp [payment,ite_mul]
  rwa [m,paid,n] at h

def hall (A : Matrix ι σ K) (b : ι → ℕ) (c : σ → ℕ) : Prop :=
  ∀ S : Finset ι, ∑ j ∈ S, b j ≤ ∑ i ∈ occurring A S, c i

def onTarget (A : Matrix ι σ K) (b : ι → ℕ) (j₀ : Option ι) (d : σ →₀ ℕ) : Prop :=
  ∃ (k : ℕ) (J : Fin k ↪ ι) (I : Fin k ↪ σ), (∀ r, j₀ ≠ some (J r)) ∧
    (A.submatrix J I).det ≠ 0 ∧ (output A b J I).coeff d ≠ 0

theorem necessary (A : Matrix ι σ K) (b : ι → ℕ) (hb : ∀ j, 1 ≤ b j)
    (j₀ : Option ι) (d : σ →₀ ℕ) (h : onTarget A b j₀ d) :
    hall A b d ∧ ∑ i, d i = ∑ j, b j := by
  obtain ⟨_,J,I,_,det,nz⟩ := h
  exact ⟨fun S => (account A b hb J I det S d nz).1,(account A b hb J I det ∅ d nz).2⟩

theorem exact_iff (split : RefinedSplitting) [CharZero K] (A : Matrix ι σ K) (b : ι → ℕ)
    (hb : ∀ j, 1 ≤ b j) (j₀ : Option ι) (d : σ →₀ ℕ) :
    onTarget A b j₀ d ↔ hall A b d ∧ ∑ i, d i = ∑ j, b j := by
  refine ⟨necessary A b hb j₀ d,?_⟩
  rintro ⟨ok,total⟩
  obtain ⟨k,J,I,avoid,det,s,nz,le⟩ := split K ι σ A b d hb ok j₀
  have eq : (∑ i, s i) = ∑ i, d i := (account A b hb J I det ∅ s nz).2.trans total.symm
  have same : s = d := by
    ext i
    exact (Finset.sum_eq_sum_iff_of_le (s:=univ) (f:=fun i => s i) (g:=fun i => d i)
      (fun j _ => le j)).mp eq i (mem_univ i)
  exact ⟨k,J,I,avoid,det,same ▸ nz⟩

/-- The actual inequality conclusion is equivalent to Hall, even for a fixed
    protected row and including unused capacity. -/
theorem capacity_iff (split : RefinedSplitting) [CharZero K] (A : Matrix ι σ K)
    (b : ι → ℕ) (hb : ∀ j, 1 ≤ b j) (j₀ : Option ι) (c : σ → ℕ) :
    (∃ d, onTarget A b j₀ d ∧ ∀ i, d i ≤ c i) ↔ hall A b c := by
  constructor
  · rintro ⟨d,w,le⟩ S
    exact ((necessary A b hb j₀ d w).1 S).trans (sum_le_sum fun i _ => le i)
  · intro yes
    obtain ⟨k,J,I,avoid,det,s,nz,le⟩ := split K ι σ A b c hb yes j₀
    exact ⟨s,⟨k,J,I,avoid,det,nz⟩,le⟩

/-- Protection cannot remove even an individual monomial from the union of supports. -/
theorem change_row (split : RefinedSplitting) [CharZero K] (A : Matrix ι σ K)
    (b : ι → ℕ) (hb : ∀ j, 1 ≤ b j) (u v : Option ι) (d : σ →₀ ℕ) :
    onTarget A b u d ↔ onTarget A b v d :=
  (exact_iff split A b hb u d).trans (exact_iff split A b hb v d).symm

#print axioms capacity_iff
#print axioms change_row
#print axioms book
#print axioms account
#print axioms necessary
#print axioms exact_iff
end List123.Audit214

namespace List123.Audit214
variable {K ι σ : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype σ]

theorem targets (A : Matrix ι σ K) (b : ι → ℕ) (hb : ∀ j, 1 ≤ b j)
    (j₀ : Option ι) (d : σ →₀ ℕ) :
    onTarget A b j₀ d ↔ hall A b d ∧ ∑ i, d i = ∑ j, b j :=
  exact_iff refined_splitting A b hb j₀ d

theorem capacities (A : Matrix ι σ K) (b : ι → ℕ) (hb : ∀ j, 1 ≤ b j)
    (j₀ : Option ι) (c : σ → ℕ) :
    (∃ d, onTarget A b j₀ d ∧ ∀ i, d i ≤ c i) ↔ hall A b c :=
  capacity_iff refined_splitting A b hb j₀ c

theorem protect (A : Matrix ι σ K) (b : ι → ℕ) (hb : ∀ j, 1 ≤ b j)
    (u v : Option ι) (d : σ →₀ ℕ) :
    onTarget A b u d ↔ onTarget A b v d :=
  change_row refined_splitting A b hb u v d

#print axioms targets
#print axioms capacities
#print axioms protect
end List123.Audit214
