import Slots
import Lueck.Background.PolynomialFunctions

/-! Polynomial checks for finding 55. Use the original polynomial
function space and coefficient maps. No quotient group is needed. -/

noncomputable section
namespace Audit195.Poly
open Lueck Module

variable {F : Type} [Field F]

theorem agree {s : Finset F} (hs : s.card = 17) {f g : F → F}
    (hf : f ∈ degreeAtMost F 16) (hg : g ∈ degreeAtMost F 16) (same : ∀ t ∈ s, f t = g t) :
    f = g := by
  have zero := degreeAtMost.eq_zero ((degreeAtMost F 16).sub_mem hf hg)
    (s := s) (by omega) (fun t ht => sub_eq_zero.mpr (same t ht))
  exact sub_eq_zero.mp (funext zero)

abbrev Coeff (F : Type) := Fin 17 → Fin 17 → F

def table (p : Coeff F) (x y : F) : F :=
  ofCoeffs (d := 16) (fun i => ofCoeffs (d := 16) (p i) y) x

theorem swap (p : Coeff F) (x y : F) :
    table p x y = table (fun i j => p j i) y x := by
  simp only [table,ofCoeffs_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem columns (p : Coeff F) (y : F) : (fun x => table p x y) ∈ degreeAtMost F 16 :=
  ofCoeffs_mem (d := 16) (fun i => ofCoeffs (d := 16) (p i) y)

theorem rows (p : Coeff F) (x : F) : table p x ∈ degreeAtMost F 16 := by
  have eq : table p x = fun y => table (fun i j => p j i) y x := funext (swap p x)
  rw [eq]
  exact columns _ _

def value (x y : F) : Coeff F →ₗ[F] F where
  toFun p := table p x y
  map_add' p q := by
    simp only [table, ofCoeffs_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [table, ofCoeffs_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

def sample (s : Finset F) : Coeff F →ₗ[F] (s → s → F) :=
  LinearMap.pi fun i => LinearMap.pi fun j => value i.val j.val

theorem sample_bijective {s : Finset F} (hs : s.card = 17) :
    Function.Bijective (sample s) := by
  have dim : finrank F (Coeff F) = finrank F (s → s → F) := by
    simp [Coeff,finrank_pi_fintype,hs]
  suffices inj : Function.Injective (sample s) from
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro p hp
  have zero : sample s p = 0 := LinearMap.mem_ker.mp hp
  have large : 16 < s.card := by omega
  change p = 0
  funext i
  apply eq_zero_of_ofCoeffs (d := 16) large
  intro y hy
  have h : (fun k => ofCoeffs (d := 16) (p k) y) = (0 : Fin 17 → F) := by
    apply eq_zero_of_ofCoeffs (d := 16) large
    intro x hx
    exact congrFun (congrFun zero ⟨x,hx⟩) ⟨y,hy⟩
  exact congrFun h i

def defect (z : F) : (Bool → Coeff F) →ₗ[F] F :=
  (value z z).comp (LinearMap.proj false) - (value z z).comp (LinearMap.proj true)

theorem agreement_test (z : F) (p : Bool → Coeff F) :
    p ∈ LinearMap.ker (defect z) ↔ table (p false) z z = table (p true) z z := by
  rw [LinearMap.mem_ker]
  exact sub_eq_zero

theorem onto (z : F) : Function.Surjective (defect z) := by
  intro r
  let p : Bool → Coeff F := fun b i j => if b = false ∧ i = 0 ∧ j = 0 then r else 0
  refine ⟨p,?_⟩
  change table (p false) z z - table (p true) z z = r
  simp [p,table,ofCoeffs_apply,ite_and]

theorem dimension (z : F) : finrank F (LinearMap.ker (defect z)) = 577 := by
  have h := (defect z).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto z), finrank_top, finrank_self] at h
  have full : finrank F (Bool → Coeff F) = 578 := by
    simp [Coeff,finrank_pi_fintype]
  omega

#print axioms agree
#print axioms swap
#print axioms columns
#print axioms rows
#print axioms sample_bijective
#print axioms agreement_test
#print axioms onto
#print axioms dimension

end Audit195.Poly
end

/-! Instantiate the propagation and reconstruction checks with the original
polynomial spaces. Finset frames record the three choices of 17 labels. -/

noncomputable section
namespace Audit195.Poly
open Audit195.Ring Audit195.Twist Lueck

variable {F : Type} [Field F]

abbrev Code (f : F → F) := f ∈ degreeAtMost F 16

structure Frame (F : Type) where
  points : Finset F
  eq : points.card = 17
  order : Fin 17 ≃ ↥points

def atIndex (u : Frame F) (i : Fin 17) : F := (u.order i).val

theorem separates (u : Frame F) : Separates Code (atIndex u) := by
  intro f g hf hg h
  refine agree u.eq hf hg ?_
  intro t ht
  obtain ⟨i,hi⟩ := u.order.surjective ⟨t,ht⟩
  have e : atIndex u i = t := congrArg Subtype.val hi
  simpa only [e] using h i

def recover (u : Frame F) (p : Data F) : Coeff F :=
  Classical.choose ((sample_bijective u.eq).surjective (fun x y => p (u.order.symm x) (u.order.symm y)))

theorem recover_correct (u : Frame F) (p : Data F) (i j : Fin 17) :
    table (recover u p) (atIndex u i) (atIndex u j) = p i j := by
  have e : sample u.points (recover u p) = fun x y => p (u.order.symm x) (u.order.symm y) :=
    Classical.choose_spec ((sample_bijective u.eq).surjective _)
  have h := congrFun (congrFun e (u.order i)) (u.order j)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact h

def chart (u : Frame F) : Chart (Code (F := F)) Code where
  xs := atIndex u
  ys := atIndex u
  x_unique := separates u
  y_unique := separates u
  extend p := table (recover u p)
  rows p := rows (recover u p)
  cols p := columns (recover u p)
  record := recover_correct u

theorem graph_577 (n : ℕ) [NeZero n] (j : Fin n) (A : F → Prop) (u a b : Frame F)
    (inside : ∀ i, A (atIndex a i)) (outside : ∀ i, ¬ A (atIndex b i))
    (straight : ¬ A (atIndex u 0)) (away : ∀ i, atIndex b i ≠ atIndex u 0) :
    let Z := {w : Loose (chart u) A A n // Restored (chart u) A A j w}
    ¬ A (atIndex u 0) ∧ ∃ (f : (Fin 577 → F) → Z) (g : Z → Fin 577 → F),
      (∀ v, g (f v) = v) ∧ (∀ w, f (g w) = w) := by
  intro Z
  let T : Samples (Base (chart u) A A n) Code Code I I :=
    { xA := atIndex a, yA := atIndex a, xB := atIndex b, yB := atIndex b
      xA_in := inside, yA_in := inside, xB_in := outside, yB_in := outside
      xA_sep := separates a, yA_sep := separates a
      xB_sep := separates b, yB_sep := separates b
      xB_avail := fun i _ => Or.inl (away i)
      yB_avail := fun _ i => Or.inr (away i) }
  exact ⟨straight,exact_577 (chart u) A A T j⟩

#print axioms separates
#print axioms recover_correct
#print axioms graph_577
end Audit195.Poly
end

/-! The pointwise solution space of the full system, with no crossings deleted. -/
noncomputable section
namespace Audit195.Poly
open Audit195.Ring Audit195.Twist Lueck Module Classical
variable {F : Type} [Field F] {n : ℕ}

abbrev Panel (F : Type) (n : ℕ) := F → Fin n → Bool → F → F
abbrev PairOfPanels (F : Type) (n : ℕ) := Panel F n × Panel F n

def angle (A : F → Prop) (x y : F) (j : Fin n) : Fin n :=
  if A x ∧ A y then turn j else j

def sheet (q : Fin n) (z x y : F) (j : Fin n) (b : Bool) : Bool :=
  if x = z ∧ y = z ∧ j = q then !b else b

/-- First component: rows. Second component: columns. All matchings are present. -/
def solutions (q : Fin n) (A : F → Prop) (z : F) : Submodule F (PairOfPanels F n) where
  carrier := {p | (∀ x j b, Code (p.1 x j b)) ∧ (∀ y j b, Code (p.2 y j b)) ∧
    ∀ x y j b, p.2 y j b x = p.1 x (angle A x y j) (sheet q z x y j b) y}
  zero_mem' := ⟨fun _ _ _ => (degreeAtMost F 16).zero_mem,
    fun _ _ _ => (degreeAtMost F 16).zero_mem, fun _ _ _ _ => rfl⟩
  add_mem' := fun {_ _} ha hb =>
    ⟨fun x j c => (degreeAtMost F 16).add_mem (ha.1 x j c) (hb.1 x j c),
     fun y j c => (degreeAtMost F 16).add_mem (ha.2.1 y j c) (hb.2.1 y j c),
     fun x y j c => congrArg₂ (· + ·) (ha.2.2 x y j c) (hb.2.2 x y j c)⟩
  smul_mem' := fun c _ ha =>
    ⟨fun x j b => (degreeAtMost F 16).smul_mem c (ha.1 x j b),
     fun y j b => (degreeAtMost F 16).smul_mem c (ha.2.1 y j b),
     fun x y j b => congrArg (fun v : F => c • v) (ha.2.2 x y j b)⟩

variable (q : Fin n) (A : F → Prop) (u : Frame F)
abbrev Valid := {w : Loose (chart u) A A n // Restored (chart u) A A q w}
abbrev System := solutions q A (atIndex u 0)

def toWord (hz : ¬ A (atIndex u 0)) (p : System q A u) : Valid q A u := by
  refine ⟨⟨p.val.1, p.val.2, p.property.1, p.property.2.1, ?_, ?_⟩, ?_⟩
  · intro x y j b available straight
    change ¬(A x ∧ A y) at straight
    change x ≠ atIndex u 0 ∨ y ≠ atIndex u 0 at available
    have away : ¬(x = atIndex u 0 ∧ y = atIndex u 0 ∧ j = q) := fun h =>
      available.elim (fun h' => h' h.1) (fun h' => h' h.2.1)
    exact (p.property.2.2 x y j b).trans (by rw [angle, sheet, ite_eq_right straight, ite_eq_right away]; rfl)
  · intro x y j b ax ay
    change A x at ax
    change A y at ay
    have away : ¬(x = atIndex u 0 ∧ y = atIndex u 0 ∧ j = q) := fun h => hz (h.1 ▸ ax)
    exact (p.property.2.2 x y j b).trans (by rw [angle, sheet, ite_eq_left ⟨ax, ay⟩, ite_eq_right away]; rfl)
  · intro j b
    have e := p.property.2.2 (atIndex u 0) (atIndex u 0) j b
    simp only [angle, sheet, hz, false_and, ite_false, true_and] at e
    exact e

def fromWord (hz : ¬ A (atIndex u 0)) (w : Valid q A u) : System q A u := by
  refine ⟨(w.val.row, w.val.col), w.val.rows, w.val.cols, ?_⟩
  intro x y j b
  change w.val.col y j b x = w.val.row x (angle A x y j) (sheet q (atIndex u 0) x y j b) y
  by_cases hit : x = atIndex u 0 ∧ y = atIndex u 0
  · obtain ⟨rfl,rfl⟩ := hit
    simp only [angle, sheet, hz, false_and, ite_false, true_and]
    exact w.property j b
  have away : ¬(x = atIndex u 0 ∧ y = atIndex u 0 ∧ j = q) := fun h => hit ⟨h.1, h.2.1⟩
  rw [sheet, ite_eq_right away, angle]
  split
  · next h => exact w.val.crossing x y j b h.1 h.2
  · next h => exact w.val.straight x y j b (show x ≠ atIndex u 0 ∨ y ≠ atIndex u 0 by
      by_cases e : x = atIndex u 0
      · exact Or.inr fun d => hit ⟨e,d⟩
      · exact Or.inl e) h

theorem identifies (hz : ¬ A (atIndex u 0)) : Function.Bijective (toWord q A u hz) := by
  constructor
  · intro x y e
    exact Subtype.ext (congrArg Subtype.val (congrArg (fromWord q A u hz) e))
  · exact fun w => ⟨fromWord q A u hz w, Subtype.ext (Word.ext rfl rfl)⟩

variable [NeZero n]

/-- A linear projection of the rows at the zeroth angle. -/
def project : System q A u →ₗ[F] (Fin 577 → F) where
  toFun p i :=
    let s := (unpack i).val
    p.val.1 (atIndex u s.2.1) 0 s.1 (atIndex u s.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projected (hz : ¬ A (atIndex u 0)) (p : System q A u) (i : Fin 577) :
    project q A u p i = decode (chart u) A A q (toWord q A u hz p) (unpack i) := rfl

theorem projection_bijective (hz : ¬ A (atIndex u 0))
    (T : Samples (Base (chart u) A A n) Code Code I I) :
    Function.Bijective (project q A u) := by
  constructor
  · intro p p' same
    apply (identifies q A u hz).injective
    have eq : decode (chart u) A A q (toWord q A u hz p) =
        decode (chart u) A A q (toWord q A u hz p') := by
      funext s
      have e := congrFun same (pack s)
      rw [projected q A u hz, projected q A u hz, unpack_pack] at e
      exact e
    exact (encode_decode _ _ _ T q _).symm.trans
      ((congrArg (encode (chart u) A A q) eq).trans (encode_decode _ _ _ T q _))
  · intro v
    obtain ⟨p, hp⟩ := (identifies q A u hz).surjective (encode (chart u) A A q (fun s => v (pack s)))
    refine ⟨p, funext fun i => ?_⟩
    rw [projected q A u hz, hp, decode_encode, pack_unpack]

theorem solution_dimension (a b : Frame F)
    (inside : ∀ i, A (atIndex a i)) (outside : ∀ i, ¬ A (atIndex b i))
    (straight : ¬ A (atIndex u 0)) (away : ∀ i, atIndex b i ≠ atIndex u 0) :
    finrank F (solutions q A (atIndex u 0)) = 577 := by
  let T : Samples (Base (chart u) A A n) Code Code I I :=
    { xA := atIndex a, yA := atIndex a, xB := atIndex b, yB := atIndex b
      xA_in := inside, yA_in := inside, xB_in := outside, yB_in := outside
      xA_sep := separates a, yA_sep := separates a
      xB_sep := separates b, yB_sep := separates b
      xB_avail := fun i _ => Or.inl (away i)
      yB_avail := fun _ i => Or.inr (away i) }
  let E := LinearEquiv.ofBijective (project q A u) (projection_bijective q A u straight T)
  exact E.finrank_eq.trans (by simp)

#print axioms identifies
#print axioms projected
#print axioms projection_bijective
#print axioms solution_dimension
end Audit195.Poly
end
noncomputable section
namespace Audit195.Poly
open Module Classical
variable {F : Type} [Field F] [Fintype F] {n : ℕ} [NeZero n]

omit [Field F] [Fintype F] in
theorem frame_for (T : Finset F) (many : 17 ≤ T.card) :
    ∃ u : Frame F, ∀ i, atIndex u i ∈ T := by
  obtain ⟨s, sub, card⟩ := Finset.exists_subset_card_eq many
  let e : Fin 17 ≃ ↥s := (Fintype.equivFinOfCardEq (by simpa using card : Fintype.card ↥s = 17)).symm
  exact ⟨⟨s,card,e⟩, fun i => sub (e i).property⟩

omit [Field F] in
theorem start_at (z : F) (many : 17 ≤ Fintype.card F) :
    ∃ u : Frame F, atIndex u 0 = z := by
  classical
  have room : 16 ≤ (Finset.univ.erase z).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨s, sub, card⟩ := Finset.exists_subset_card_eq room
  let t := insert z s
  have fresh : z ∉ s := fun hz => (Finset.mem_erase.mp (sub hz)).1 rfl
  have size : t.card = 17 := by rw [show t = insert z s from rfl, Finset.card_insert_of_notMem fresh, card]
  let e : Fin 17 ≃ ↥t := (Fintype.equivFinOfCardEq (by simpa using size : Fintype.card ↥t = 17)).symm
  let a : ↥t := ⟨z,Finset.mem_insert_self _ _⟩
  refine ⟨⟨t, size, (Equiv.swap 0 (e.symm a)).trans e⟩,?_⟩
  change (e (Equiv.swap 0 (e.symm a) 0)).val = z
  rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

theorem field64 (q : Fin n) (A : Finset F) (z : F)
    (order : Fintype.card F = 64) (half : A.card = 32) (hz : z ∉ A) :
    finrank F (solutions q (fun x => x ∈ A) z) = 577 := by
  classical
  have other : 17 ≤ (Aᶜ.erase z).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hz), Finset.card_compl, order, half]
    decide
  obtain ⟨a, ha⟩ := frame_for A (by omega)
  obtain ⟨b, hb⟩ := frame_for _ other
  obtain ⟨u, hu⟩ := start_at z (by omega)
  rw [← hu]
  exact solution_dimension q (fun x => x ∈ A) u a b ha
    (fun i => Finset.mem_compl.mp (Finset.mem_erase.mp (hb i)).2)
    (by rw [hu]; exact hz) (fun i => by rw [hu]; exact (Finset.mem_erase.mp (hb i)).1)

#print axioms frame_for
#print axioms start_at
#print axioms field64
end Audit195.Poly
end
