noncomputable section
namespace RelationGap.Tape
open Subgroup
open scoped commutatorElement

-- Translate the segment so its leftmost pair of vertices is numbered zero.
def pos (j : ℕ) : G →* G := (MulAut.conj (G.t ^ j)).toMonoidHom

theorem pos_zero (x : G) : pos 0 x = x := by simp [pos]
theorem pos_next (j : ℕ) (x : G) : pos (j+1) x = G.t * pos j x * G.t⁻¹ := by
  simp [pos, pow_succ', mul_assoc]

def letters : Set G := {G.a,G.b,G.u,G.v}
def segment (r : ℕ) : Subgroup G := closure (⋃ i : Fin (r+1), pos i.val '' letters)

theorem segment_fg (r : ℕ) : (segment r).FG := by
  have h : letters.Finite := by simp [letters]
  exact (fg_iff _).2 ⟨_,rfl,Set.finite_iUnion fun i : Fin (r+1) => h.image (pos i.val)⟩

theorem vertex {r j : ℕ} (le : j ≤ r) (x : G) (hx : x ∈ letters) : pos j x ∈ segment r :=
  subset_closure (Set.mem_iUnion.2 ⟨⟨j,Nat.lt_succ_of_le le⟩, x,hx,rfl⟩)

-- Lower bound by explicit group identities.
theorem braid_layer {P : Subgroup G} {x y : G} {i : ℕ} (braid : Braid x y)
    (hx : x ∈ layer P i) (hy : y ∈ P) : y ∈ layer P i := by
  have := layer_conj (P.mul_mem (layer_le P i hx) hy) hx
  rwa [braid.conj] at this

theorem braid_next {P : Subgroup G} {x y : G} {i : ℕ} (braid : Braid x y)
    (hx : x ∈ layer P i) (hy : y ∈ P) : x * y⁻¹ ∈ layer P (i+1) := by
  have eq : ⁅x,x*y⁆ = x*y⁻¹ := by
    calc ⁅x,x*y⁆ = x * ((x*y)*x*(x*y)⁻¹)⁻¹ := by rw [commutatorElement_def]; group
      _ = x*y⁻¹ := by rw [braid.conj]
  rw [← eq, layer_succ]
  exact commutator_mem_commutator hx ((layer P i).mul_mem hx (braid_layer braid hx hy))

theorem quaternion : ⁅G.u*G.v⁻¹, G.u⁻¹*G.v⁆ = (G.u * G.v)^3 := by
  have h : ⁅SL₂₃.u*SL₂₃.v⁻¹, SL₂₃.u⁻¹*SL₂₃.v⁆ = (SL₂₃.u * SL₂₃.v)^3 := by decide +kernel
  simpa using congrArg G.ofSL h

theorem gain {P : Subgroup G} (f : G →* G) {i : ℕ} (ha : f G.a ∈ layer P i)
    (hb : f G.b ∈ P) (hv : f G.v ∈ P) : f (G.t * G.a * G.t⁻¹) ∈ layer P (i+3) := by
  have h := G.relations.map f
  have u : f G.u ∈ layer P (i+1) := h.u_eq.symm ▸ braid_next h.ab ha hb
  have x := braid_next h.uv u hv
  have y := layer_conj (P.inv_mem (layer_le P (i+1) u)) ((layer P (i+2)).inv_mem x)
  have y' : (f G.u)⁻¹ * f G.v ∈ layer P (i+2) := by
    simpa [mul_assoc] using y
  rw [G.relations.conj_a, ← quaternion, map_commutatorElement, map_mul, map_inv, map_mul, map_inv,
    show i+3 = i+2+1 by rfl, layer_succ]
  exact commutator_mem_commutator x y'

theorem survives (r : ℕ) : ∀ j ≤ r, pos j G.a ∈ layer (segment r) (3*j) := by
  intro j hj
  induction j with
  | zero =>
    rw [Nat.mul_zero, layer_zero]
    exact vertex hj _ (by simp [letters])
  | succ j ih =>
    have step := gain (pos j) (ih (by omega)) (vertex (by omega) _ (by simp [letters]))
      (vertex (by omega) _ (by simp [letters]))
    rw [Nat.mul_succ, show pos (j+1) G.a = pos j (G.t * G.a * G.t⁻¹) by simp [pos,pow_succ,mul_assoc]]
    exact step

-- The leftmost coordinate is central, so one commutator step clears it.
def initial : Subgroup G :=
  (⨅ s : Tape ℤ, (center SL₂₃).comap
    (front (le_refl (rightOf (-1))) s (s.head-1) (by omega))).map (rightOf (-1)).subtype

theorem initial_iff {g : G} : g ∈ initial ↔ g ∈ rightOf (-1) ∧
    ∀ s : Tape ℤ, multiplier g s (s.head-1) ∈ center SL₂₃ := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.2, fun s => (mem_iInf.mp hx) s⟩
  · rintro ⟨h,l⟩
    exact ⟨⟨g,h⟩,mem_iInf.mpr (fun s => l s),rfl⟩

theorem zero_initial : rightOf 0 ≤ initial := by
  intro g hg
  refine initial_iff.mpr ⟨rightOf_anti (by omega) hg, fun s => ?_⟩
  rw [multiplier,hg.2 s _ (by omega),mul_inv_cancel]
  exact one_mem _

theorem letter_initial {x : G} (hx : x ∈ letters) : x ∈ initial := by
  have a : G.a ∈ initial := by
    refine initial_iff.mpr ⟨⟨rfl, fun s i hi => ?_⟩, fun s => ?_⟩
    · simp [show i ≠ s.head - 1 by omega]
    · simpa [multiplier] using (mem_center_iff.2 SL₂₃.z_central : SL₂₃.z ∈ center SL₂₃)
  have mat (q : SL₂₃) : G.ofSL q ∈ initial := by
    have h : shift.comp G.ofSL = 1 :=
      MonoidHom.eq_of_eqOn_dense SL₂₃.generators (by rintro _ (rfl | rfl) <;> simp <;> rfl)
    exact zero_initial ⟨DFunLike.congr_fun h q, fun s i hi => by simp [smul_cell,show i ≠ s.head by omega]⟩
  have u : G.u ∈ initial := G.ofSL_u ▸ mat _
  rcases hx with rfl | rfl | rfl | rfl
  · exact a
  · simpa [G.relations.u_eq] using initial.mul_mem (initial.inv_mem u) a
  · exact u
  · exact G.ofSL_v ▸ mat _

theorem segment_initial (r : ℕ) : segment r ≤ initial := by
  apply (closure_le _).2
  intro g hg
  obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp hg
  suffices ∀ j : ℕ, pos j x ∈ initial from this _
  intro j
  induction j with
  | zero => rw [pos_zero]; exact letter_initial hx
  | succ j ih =>
    have prev := (initial_iff.mp ih).1
    rw [pos_next]
    refine zero_initial ⟨by rw [map_mul,map_mul,map_inv,prev.1,mul_one,mul_inv_cancel], fun s k hk => ?_⟩
    rw [mul_smul,mul_smul,t_smul]
    simpa only [t_inv_smul] using prev.2 (G.t⁻¹ • s) k (by simp; omega)

theorem clear_first {P : Subgroup G} (hp : P ≤ initial) : layer P 1 ≤ rightOf 0 := by
  have left : P ≤ rightOf (-1) := fun _ hx => (initial_iff.mp (hp hx)).1
  rw [layer_succ, layer_zero]
  refine commutator_le.2 fun x hx y hy => ?_
  have prev := left (P.commutator_le_self (commutator_mem_commutator hx hy))
  refine ⟨prev.1, fun s i hi => ?_⟩
  by_cases he : i < s.head + (-1)
  · exact prev.2 s i he
  obtain rfl : i = s.head - 1 := by omega
  let f := front left s (s.head-1) (by omega)
  have fx : f ⟨x,hx⟩ ∈ center SL₂₃ := (initial_iff.mp (hp hx)).2 s
  have comm : f ⁅(⟨x,hx⟩ : P),⟨y,hy⟩⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp fx _).symm
  exact mul_inv_eq_one.1 comm

theorem shifted_fails (j : ℕ) : pos j G.a ∉ rightOf j := by
  have action (k : ℕ) (s : Tape ℤ) : (pos k G.a • s).cell (s.head + k - 1) = SL₂₃.z * s.cell (s.head + k - 1) := by
    induction k generalizing s with
    | zero => simp [pos_zero]
    | succ k ih =>
      rw [pos_next, mul_smul, mul_smul, t_smul]
      have eq : s.head + ((k+1 : ℕ) : ℤ) - 1 = (G.t⁻¹ • s).head + k - 1 := by simp; omega
      rw [eq]
      simpa only [t_inv_smul] using ih (G.t⁻¹ • s)
  intro h
  let s := blank ℤ
  have eq := (h.2 s _ (show s.head + j - 1 < s.head + j by omega)).symm.trans (action j s)
  exact (by decide +kernel : SL₂₃.z ≠ 1) (by simpa [s,blank] using eq.symm)

-- Deleting the leftmost A removes precisely the extra initial step.
def suffix : Subgroup G :=
  closure ({G.u,G.v} ∪ ⋃ i : ℕ, pos (i+1) '' letters)

theorem suffix_bound (r : ℕ) : pos r G.a ∉ layer suffix (3*r) := by
  have mat (q : SL₂₃) : G.ofSL q ∈ rightOf 0 := by
    have h : shift.comp G.ofSL = 1 :=
      MonoidHom.eq_of_eqOn_dense SL₂₃.generators (by rintro _ (rfl | rfl) <;> simp <;> rfl)
    exact ⟨DFunLike.congr_fun h q, fun s i hi => by simp [smul_cell,show i ≠ s.head by omega]⟩
  have start : suffix ≤ rightOf 0 := by
    apply (closure_le _).2
    rintro g ((rfl|rfl)|h)
    · exact G.ofSL_u ▸ mat _
    · exact G.ofSL_v ▸ mat _
    obtain ⟨j,x,hx,rfl⟩ := Set.mem_iUnion.mp h
    have prev := (initial_iff.mp (segment_initial j (vertex le_rfl x hx))).1
    rw [pos_next]
    refine ⟨by rw [map_mul,map_mul,map_inv,prev.1,mul_one,mul_inv_cancel], fun s k hk => ?_⟩
    rw [mul_smul,mul_smul,t_smul]
    simpa only [t_inv_smul] using prev.2 (G.t⁻¹ • s) k (by simp; omega)
  exact fun h => shifted_fails r (rightOf_anti (by omega) (advance_many start r h))

theorem segment_exact (r : ℕ) :
    (segment r).FG ∧ pos r G.a ∈ layer (segment r) (3*r) ∧ pos r G.a ∉ layer (segment r) (3*r+1) := by
  refine ⟨segment_fg r,survives r r le_rfl,?_⟩
  rw [add_comm,layer_add]
  exact fun h => shifted_fails r (rightOf_anti (by omega) (advance_many (clear_first (segment_initial r)) r h))

end RelationGap.Tape
end
