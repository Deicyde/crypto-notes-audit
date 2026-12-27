import Std

/- Independent finite-set model. Sets are duplicate-free lists modulo permutation.
   A character is specified by its bit before the map b ↦ (-1)^b. -/
namespace Audit204

variable {ι : Type}

def parity (S : List ι) (f : ι → Bool) : Nat := S.countP f % 2

def Same (V : (ι → Bool) → Prop) (S T : List ι) : Prop :=
  ∀ f, V f → parity S f = parity T f

def Far (V : (ι → Bool) → Prop) (k : Nat) : Prop :=
  ∀ S : List ι, S.Nodup → S.length ≤ k → (∀ f, V f → parity S f = 0) → S = []

def UniqueLow (V : (ι → Bool) → Prop) (d : Nat) : Prop :=
  ∀ S T : List ι, S.Nodup → T.Nodup → S.length ≤ d → T.length ≤ d →
    Same V S T → S.Perm T

variable {V : (ι → Bool) → Prop} {d k : Nat}

/-- The use of separation requires just one supported injective hash per set. -/
def Separates (V : (ι → Bool) → Prop) (k : Nat) (Y : Type) [DecidableEq Y] : Prop :=
  ∀ S : List ι, S.Nodup → S.length ≤ k →
    ∃ h : ι → Y, (∀ y, V (fun i => decide (h i = y))) ∧
      ∀ i ∈ S, ∀ j ∈ S, h i = h j → i = j

theorem far_of_separation {Y : Type} [DecidableEq Y] (h : Separates V k Y) : Far V k := by
  classical
  intro S nd short even
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨φ, hb, inj⟩ := h S nd short
  have eqn : S.countP (fun i => decide (φ i = φ z)) = S.count z := by
    rw [List.count_eq_countP]
    apply List.countP_congr
    intro i hi
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact ⟨inj i hi z hz, congrArg φ⟩
  have e := even _ (hb (φ z))
  rw [parity, eqn, nd.count, ite_eq_left hz] at e
  contradiction

private theorem filtered {S : List ι} (h : S.Nodup) (p : ι → Bool) :
    (S.filter p).Nodup := h.sublist (List.filter_sublist)

theorem unique_of_far (h : Far V (2 * d)) : UniqueLow V d := by
  classical
  intro S T hs ht ls lt same
  let p := fun i => decide (i ∈ T)
  let q := fun i => decide (i ∈ S)
  let A := S.filter (fun i => !p i)
  let B := T.filter (fun i => !q i)
  have common : (S.filter p).Perm (T.filter q) := by
    apply (List.perm_ext_iff_of_nodup (filtered hs _) (filtered ht _)).mpr
    intro i
    simp [p, q, and_comm]
  have nodup : (A ++ B).Nodup := by
    refine List.nodup_append.mpr ⟨filtered hs _, filtered ht _, ?_⟩
    intro x hx y hy e
    subst y
    simp [A, p] at hx
    exact hx.2 (List.mem_filter.mp hy).1
  have short : (A ++ B).length ≤ 2 * d := by
    have a : A.length ≤ S.length := List.length_filter_le _ _
    have b : B.length ≤ T.length := List.length_filter_le _ _
    rw [List.length_append]
    omega
  have even : ∀ f, V f → parity (A ++ B) f = 0 := by
    intro f hf
    have e := same f hf
    have a : (S.filter p).countP f + A.countP f = S.countP f := by
      rw [← List.countP_append]
      exact (List.filter_append_perm p S).countP_eq f
    have b : (T.filter q).countP f + B.countP f = T.countP f := by
      rw [← List.countP_append]
      exact (List.filter_append_perm q T).countP_eq f
    have c := common.countP_eq f
    unfold parity at *
    rw [List.countP_append]
    omega
  have empty := h _ nodup short even
  apply (List.perm_ext_iff_of_nodup hs ht).mpr
  intro i
  have absent : i ∉ A ++ B := by rw [empty]; simp
  simp [A, B, p, q] at absent
  exact ⟨absent.1, absent.2⟩

theorem far_of_unique (h : UniqueLow V d) : Far V (2 * d) := by
  intro U nd short even
  let S := U.take d
  let T := U.drop d
  have join : S ++ T = U := List.take_append_drop d U
  have parts := List.nodup_append.mp (show (S ++ T).Nodup from join.symm ▸ nd)
  have ls : S.length ≤ d := by simp [S]; omega
  have lt : T.length ≤ d := by rw [show T = U.drop d from rfl, List.length_drop]; omega
  have same : Same V S T := by
    intro f hf
    have e := even f hf
    rw [← join, parity, List.countP_append] at e
    unfold parity
    omega
  have perm := h S T parts.1 parts.2.1 ls lt same
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  rw [← join, List.mem_append] at hi
  have mem : i ∈ S := hi.elim id (perm.mem_iff.mpr)
  exact parts.2.2 i mem i (perm.mem_iff.mp mem) rfl

theorem exact_threshold : Far V (2 * d) ↔ UniqueLow V d :=
  ⟨unique_of_far, far_of_unique⟩

/-- A consistent choice of shortest representative for each character on V.
    The length condition is stated relative to *each* input for that character. -/
structure Choice (V : (ι → Bool) → Prop) (r : List ι → List ι) : Prop where
  valid : ∀ S, S.Nodup → (r S).Nodup
  short : ∀ S, S.Nodup → (r S).length ≤ S.length
  represents : ∀ S, S.Nodup → Same V S (r S)
  consistent : ∀ S T, S.Nodup → T.Nodup → Same V S T → (r S).Perm (r T)

/-- For each low subset and coordinate, the subset and its chosen representative
    make the same decision to include the term at that coordinate. -/
def Agrees (r : List ι → List ι) (d : Nat) : Prop :=
  ∀ S : List ι, S.Nodup → S.length ≤ d → ∀ i, i ∈ S ↔ i ∈ r S

theorem exact_index_agreement {r : List ι → List ι} (c : Choice V r) :
    Far V (2 * d) ↔ Agrees r d := by
  rw [exact_threshold]
  constructor
  · intro h S nd low i
    exact (h S (r S) nd (c.valid S nd) low (Nat.le_trans (c.short S nd) low)
      (c.represents S nd)).mem_iff
  · intro h S T hs ht ls lt same
    apply (List.perm_ext_iff_of_nodup hs ht).mpr
    intro i
    exact (h S hs ls i).trans ((c.consistent S T hs ht same).mem_iff.trans (h T ht lt i).symm)

theorem guards {Y : Type} [DecidableEq Y] (h : Separates V (100 * d) Y)
    {r : List ι → List ι} (c : Choice V r) : Agrees r d ∧ Far V (4 * d) := by
  have far := far_of_separation h
  constructor
  · apply (exact_index_agreement c).mp
    exact fun S hs ls => far S hs (by omega)
  · exact fun S hs ls => far S hs (by omega)

#print axioms far_of_separation
#print axioms exact_threshold
#print axioms exact_index_agreement
#print axioms guards

end Audit204
