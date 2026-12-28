import Projection
import Gamma

/-! Extract the ten interval conditions from every completion. -/
namespace Rank208
open FourierGrowth Clifford

variable {R : Type} [Ring R]

theorem reconstruct {o u v w y z a q d b c : R}
    (h : test 5 4 (row o u v w y z a q d b c)) :
    u+u-o = (b+b-o)+(c+c-o) ∧ v+v-o = (c+c-o)+(d+d-o) ∧
    w+w-o = (a+a-o)+(b+b-o) ∧
    o-(y+y) = (a+a-o)+(b+b-o)+(c+c-o)+(d+d-o) ∧
    o-(z+z) = (a+a-o)+(b+b-o)+(c+c-o) ∧
    o-(q+q) = (b+b-o)+(c+c-o)+(d+d-o) := by
  norm_num [test,row] at h
  obtain ⟨l,r,s,t,p,m⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination (norm := noncomm_ring) l + r + s + t - 2*p + 3*m
  · linear_combination (norm := noncomm_ring) -l - r + s + t + m
  · linear_combination (norm := noncomm_ring) -l + r - s + t + m
  · linear_combination (norm := noncomm_ring) -l + r + s + t - 2*p + 3*m
  · linear_combination (norm := noncomm_ring) 2*t - 2*p + 2*m
  · linear_combination (norm := noncomm_ring) 2*m

theorem reflected {p : R} (h : p*p = p) :
    (p+p-1)^2 = 1 ∧ (1-(p+p))^2 = 1 := by
  have e : (p+p-1)^2 = 1 := by
    rw [pow_two, sub_mul,mul_sub, mul_one, one_mul, add_mul, mul_add,h]
    abel
  exact ⟨e, by rw [← neg_sub,neg_sq,e]⟩

def center (f : ℕ → R) (i : ℕ) := f i + f i - 1

theorem intervals {f : ℕ → R} (idem : ∀ k, f k*f k = f k)
    (low : test 5 4 (row 1 (f 0) (f 3) (f 5) (f 6) (f 9)
      (f 10) (f 17) (f 20) (f 27) (f 29))) :
    let a := center f 10
    let b := center f 27
    let c := center f 29
    let d := center f 20
    Intervals a b c d ∧ ∀ i, free i = true →
      ∃ w ∈ [a,b,c,d,a+b,b+c,c+d,a+b+c,b+c+d,a+b+c+d],
        w = f i+f i-1 ∨ w = 1-(f i+f i) := by
  obtain ⟨e0,e3,e5,e6,e9,e17⟩ := reconstruct low
  have sa i := (reflected (idem i)).1
  have sb i := (reflected (idem i)).2
  dsimp only [center]
  constructor
  · exact ⟨sa 10,sa 27,sa 29,sa 20, e5 ▸ sa 5, e0 ▸ sa 0, e3 ▸ sa 3,
      e9 ▸ sb 9, e17 ▸ sb 17, e6 ▸ sb 6⟩
  · intro i hi
    have h : i ∈ [0,3,5,6,9,10,17,20,27,29] := List.contains_iff_mem.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_, by simp, Or.inl e0.symm⟩
    · exact ⟨_, by simp, Or.inl e3.symm⟩
    · exact ⟨_, by simp, Or.inl e5.symm⟩
    · exact ⟨_, by simp, Or.inr e6.symm⟩
    · exact ⟨_, by simp, Or.inr e9.symm⟩
    · exact ⟨f 10+f 10-1, by simp, Or.inl rfl⟩
    · exact ⟨_, by simp, Or.inr e17.symm⟩
    · exact ⟨f 20+f 20-1, by simp, Or.inl rfl⟩
    · exact ⟨f 27+f 27-1, by simp, Or.inl rfl⟩
    · exact ⟨f 29+f 29-1, by simp, Or.inl rfl⟩

section Main
variable {K : Type} [Field K] {r : ℕ}

theorem table_test {n d : ℕ} (f : ℕ → Mat K r)
    (h : ∀ i j, test n d (fun k => f k i j)) : test n d f := by
  induction n generalizing d f with
  | zero =>
    cases d
    · rw [test]
      ext i j
      exact h i j
    · trivial
  | succ n ih =>
    cases d <;> rw [test] <;>
      exact ⟨ih _ (fun i j => (h i j).1),ih _ (fun i j => (h i j).2)⟩

theorem full_table {P : Poly K r} (good : Good P) :
    test 5 4 (filled (valueAt P)) := by
  apply table_test
  intro i j
  apply (degree_iff (d:=3) (n:=5) _).mp
  refine ⟨P i j,good.1 i j,fun x => ?_⟩
  have eq := congrFun (representation good.2.2) x
  change filled (valueAt P) (mask 5 x) = valueAt P x at eq
  exact congrArg (fun M : Mat K r => M i j) eq

theorem map_intervals {S : Type} [Ring S] {a b c d : R} (φ : R →+* S)
    (h : Intervals a b c d) : Intervals (φ a) (φ b) (φ c) (φ d) := by
  have e (x : R) (hx : x^2 = 1) : (φ x)^2 = 1 := by rw [← map_pow, hx, map_one]
  refine ⟨e a h.ha,e b h.hb,e c h.hc,e d h.hd,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [← map_add]
  all_goals apply e
  exacts [h.hab,h.hbc,h.hcd,h.habc,h.hbcd,h.habcd]

theorem no_two (two : (2:K) = 0) {P : Poly K r} (pos : 0 < r) (good : Good P) : False := by
  let : NeZero r := ⟨pos.ne'⟩
  have z (M : Mat K r) : M+M = 0 := by rw [← two_smul K, two, zero_smul]
  obtain ⟨e,_⟩ := reconstruct (full_table good)
  simp only [z, zero_sub] at e
  exact (neg_ne_zero.mpr one_ne_zero) e

theorem double_rank [NeZero (2:K)] {P : Poly K r} (good : Good P) (i : ℕ) (hi : free i = true) :
    r = 2 * (valueAt P (point 5 i)).rank := by
  let f := fun i => valueAt P (point 5 i)
  have idem (i) : f i * f i = f i := good.2.1 _
  obtain ⟨h, entries⟩ := intervals (f := f) idem (full_table good)
  let φ : Mat K r →+* Module.End K (Fin r → K) := Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom
  obtain ⟨w,mem,he⟩ := entries i hi
  have hm : φ w ∈ [φ (center f 10),φ (center f 27),φ (center f 29),φ (center f 20),
      φ (center f 10)+φ (center f 27),φ (center f 27)+φ (center f 29),φ (center f 29)+φ (center f 20),
      φ (center f 10)+φ (center f 27)+φ (center f 29),φ (center f 27)+φ (center f 29)+φ (center f 20),
      φ (center f 10)+φ (center f 27)+φ (center f 29)+φ (center f 20)] := by
    simpa only [List.map_cons,List.map_nil,map_add] using List.mem_map_of_mem (f := φ) mem
  have hh := every_interval (map_intervals φ h) (φ w) hm
  have heq : φ w = φ (f i) + φ (f i) - 1 ∨ φ w = 1 - (φ (f i) + φ (f i)) := by
    rcases he with e|e
    · left; rw [e,map_sub,map_add,map_one]
    · right; rw [e,map_sub,map_add,map_one]
  have eq := projection_rank hh (by rw [← map_mul, idem]) heq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at eq
  exact eq

theorem shape [NeZero (2:K)] [NeZero (10:K)] {P : Poly K r} (good : Good P) :
    ∃ k : ℕ, r = 4*k ∧ ∀ i, free i = true → (valueAt P (point 5 i)).rank = 2*k := by
  let f := fun i => valueAt P (point 5 i)
  have idem (i) : f i * f i = f i := good.2.1 _
  obtain ⟨h, _⟩ := intervals (f := f) idem (full_table good)
  let φ : Mat K r →+* Module.End K (Fin r → K) := Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom
  obtain ⟨k,order⟩ := divisible (map_intervals φ h)
  have hk : r = 4*k := by simpa using order
  refine ⟨k,hk,fun i hi => ?_⟩
  have eq := double_rank good i hi
  omega

theorem feasible : ∃ P : Poly ℂ 4, Good P := by
  obtain ⟨a,b,c,d,h⟩ := gamma_exists
  obtain ⟨P,hp,_⟩ := realize h
  exact ⟨P,hp⟩

theorem sharp :
    IsLeast {r : ℕ | 0 < r ∧ ∃ P : Poly ℂ r, Good P} 4 := by
  refine ⟨⟨by decide,feasible⟩,?_⟩
  rintro r ⟨hr,P,hp⟩
  let : NeZero (10:ℂ) := ⟨by norm_num⟩
  obtain ⟨k,h,_⟩ := shape hp
  omega

theorem ranks [NeZero (2:K)] {P : Poly K r} (pos : 0 < r) (good : Good P) (i : ℕ) (hi : i < 32) :
    normalizedRank P (point 5 i) = if free i then 1/2 else if high i then 1 else 0 := by
  have hpos : (r:ℝ) ≠ 0 := by positivity
  rw [normalizedRank]
  cases e : free i with
  | false =>
    rw [good.2.2 i hi e]
    cases high i <;> simp [hpos]
  | true =>
    simp only [ite_true]
    apply (div_eq_iff hpos).mpr
    have hk : (r : ℝ) = 2 * ((valueAt P (point 5 i)).rank : ℝ) := by
      exact_mod_cast double_rank good i e
    rw [hk]
    ring

#print axioms reconstruct
#print axioms reflected
#print axioms intervals
#print axioms table_test
#print axioms full_table
#print axioms map_intervals
#print axioms no_two
#print axioms double_rank
#print axioms shape
#print axioms feasible
#print axioms sharp
#print axioms ranks
end Main
end Rank208
