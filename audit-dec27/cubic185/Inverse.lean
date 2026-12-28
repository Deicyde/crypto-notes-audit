import Charge

/-! Strict cost accounting on the original graph. The proof adapts the port
accounting and volume comparison in Note 185, Cubic.lean lines 198–256. -/

noncomputable section
namespace MinimumBisection.Cubic.IsLongCycle
open Finset

variable {V : Type} [Fintype V] {t : ℕ}
    {next : Equiv.Perm (Index V t)} (h : IsLongCycle next) {G : SimpleGraph V}
include h

open Classical in
theorem priced (S : Finset (Node V t)) :
    ∃ T : Finset V, ∃ R : ℕ,
      2 * G.cutSize T + R ≤ (clouds G next).cutSize S ∧
      #S ≤ #T * Fintype.card (Index V t) ^ 2 + R * Fintype.card (Index V t) ∧
      #T * Fintype.card (Index V t) ^ 2 ≤ #S + R * Fintype.card (Index V t) ∧
      (R = 0 → S = (T ×ˢ univ) ×ˢ univ) ∧
      ∀ (v : V) (I : Finset (Index V t)) (pick : Index V t → Index V t),
        #{i ∈ I | ¬ (((v,i),pick i) ∈ S ↔ v ∈ T)} ≤ R := by
  classical
  choose side few using fun v => h.both_exits S (fun i j => ((v,i),j))
    (fun i => (link G (v,i)).1 ≠ v) (le_trans (by apply le_of_eq; congr!) (two_local (t:=t) G v))
  let T : Finset V := {v | side v}
  let stray : Finset (V × Index V t) := {p | ∃ j, ¬((p,j) ∈ S ↔ side p.1)}
  let bad : Finset (V × Index V t) :=
    {p | (∃ j, ¬((p,j) ∈ S ↔ side p.1)) ∧ (link G p).1 ≠ p.1}
  have follows (p) (hp : p ∉ stray) (j) : (p,j) ∈ S ↔ p.1 ∈ T := by
    rw [mem_filter, and_iff_right (mem_univ _)] at hp ⊢
    exact not_not.1 (not_exists.1 hp j)
  have paid : #stray + #bad + ∑ p, leaves S (port p) (port (link G p)) ≤
      (clouds G next).cutSize S := by
    have atPorts (p : V × Index V t) : ∑ j, leaves S (p,j) (partner G (p,j)) =
        ∑ j, leaves S (p,j) ((p.1,j),p.2) + leaves S (port p) (port (link G p)) := by
      rw [← Fintype.sum_ite_eq' p.2 fun _ => leaves S (port p) (port (link G p)), ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by by_cases hj : j = p.2 <;> simp [partner,hj,leaves]
    have inner : #stray + #bad ≤
        (∑ p : V × Index V t, ∑ j, leaves S (p,j) (p,next j)) +
        (∑ p : V × Index V t, ∑ j, leaves S (p,j) (p,next.symm j)) +
        ∑ p : V × Index V t, ∑ j, leaves S (p,j) ((p.1,j),p.2) := by
      simp only [stray,bad,card_filter,Fintype.sum_prod_type (α₁ := V),← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      have fv := few v
      simp only [card_filter,← sum_add_distrib] at fv
      exact le_trans (by apply le_of_eq; congr!) fv
    rw [cutSize_eq_sum_leaves,Fintype.sum_prod_type (α₁ := V × Index V t)]
    simp only [h.sum_neighbors,sum_add_distrib,atPorts]
    omega
  have blame (p : V × Index V t) : leaves T p.1 (link G p).1 ≤ leaves S (port p) (port (link G p)) +
      (if p ∈ bad ∧ p.1 ∈ T then 1 else 0) + if link G p ∈ bad ∧ (link G p).1 ∉ T then 1 else 0 := by
    by_cases he : (link G p).1 = p.1
    · rw [he]
      simp [leaves]
    have follows' (q : V × Index V t) (e : (link G q).1 ≠ q.1) (hq : q ∉ bad) :
        port q ∈ S ↔ q.1 ∈ T := by
      apply follows q _ q.2
      intro miss
      exact hq (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp miss).2,e⟩)
    have ee : (link G (link G p)).1 ≠ (link G p).1 := by rw [link_involutive G p]; exact fun eq => he eq.symm
    have left := follows' p he
    have right := follows' (link G p) ee
    clear_value T bad
    clear paid few follows follows'
    unfold leaves
    grind
  have once : (∑ p, if p ∈ bad ∧ p.1 ∈ T then 1 else 0) +
      (∑ p, if p ∈ bad ∧ p.1 ∉ T then 1 else 0) = #bad := by
    rw [← sum_add_distrib,card_eq_sum_ones,← Fintype.sum_ite_mem bad]
    exact sum_congr rfl fun p _ => by by_cases hp : p.1 ∈ T <;> simp [hp]
  have total := sum_le_sum fun p (_ : p ∈ univ) => blame p
  rw [sum_leaves_link,sum_add_distrib,sum_add_distrib,
    (link_involutive G).bijective.sum_comp fun p => if p ∈ bad ∧ p.1 ∉ T then 1 else 0] at total
  have close {A B : Finset (Node V t)} (hAB : ∀ p ∉ stray, ∀ j, (p,j) ∈ A → (p,j) ∈ B) :
      #A ≤ #B + #(stray ×ˢ (univ : Finset (Index V t))) :=
    (card_le_card fun x hx => mem_union.2 <| or_iff_not_imp_right.2 fun hp =>
      hAB x.1 (by simpa using hp) x.2 hx).trans (card_union_le ..)
  have above := close (A := S) (B := (T ×ˢ univ) ×ˢ univ) fun p hp j => by simp [follows p hp j]
  have below := close (A := (T ×ˢ univ) ×ˢ univ) (B := S) fun p hp j => by simp [follows p hp j]
  simp only [card_product,card_univ,Nat.mul_assoc] at above below
  refine ⟨T,#stray,by omega,by rwa [pow_two],by rwa [pow_two],?_,?_⟩
  · intro zero
    ext ⟨p,j⟩
    have fl := follows p (by simp [card_eq_zero.mp zero]) j
    simpa using fl
  · intro v I pick
    apply card_le_card_of_injOn (fun i => (v,i))
    · intro i hi
      by_contra hn
      exact (mem_filter.mp hi).2 (follows (v,i) hn (pick i))
    · intro i _ j _ eq
      exact congrArg Prod.snd eq

#print axioms priced

end MinimumBisection.Cubic.IsLongCycle
end

/-! Denominator control for nonempty two-way partitions after rounding. -/

namespace MinimumBisection.Cubic

theorem move_one {s u x y L : ℚ} (hx : 0 ≤ x) (ht : 0 < x+y) (hl : 0 < L)
    (total : s+u = x+y) (direction : x ≤ s) (movement : s ≤ x+L) :
    s*u < x*y + L*(x+y) := by
  have eq : s*u = x*y + (s-x)*(y-s) := by
    rw [show u = x+y-s by linarith]
    ring
  rw [eq]
  apply add_lt_add_right
  rcases direction.eq_or_lt with he | hd
  · rw [he,sub_self,zero_mul]
    exact mul_pos hl (by linarith)
  · have strict := mul_lt_mul_of_pos_left (show y-s < x+y by linarith) (sub_pos.mpr hd)
    exact strict.trans_le (mul_le_mul_of_nonneg_right (by linarith) ht.le)

theorem pair_price {s u x y d R : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < x+y)
    (room : 2*(x+y) ≤ d) (total : s+u = (x+y)*d^2)
    (above : s ≤ x*d^2 + R*d) (below : x*d^2 ≤ s + R*d) (hr : 0 < R) :
    2*(s*u) < d^4 * (2*(x*y)+R) := by
  have hd : 0 < d := by linarith
  rw [add_mul] at total
  have ht' : 0 < x*d^2 + y*d^2 := by rw [← add_mul]; positivity
  have bill : s*u < x*d^2 * (y*d^2) + R*d*(x*d^2 + y*d^2) := by
    rcases le_total (x*d^2) s with a|a
    · exact move_one (by positivity) ht' (by positivity) total a above
    · rw [mul_comm s u,mul_comm (x*d^2) (y*d^2),add_comm (x*d^2) (y*d^2)]
      apply move_one (by positivity) (by linarith) (by positivity) <;> linarith
  have price := mul_le_mul_of_nonneg_right room (by positivity : 0 ≤ R*d^3)
  linarith only [bill,price]

theorem sparse_price {s u x y d R p C τ : ℚ} (hs : 0 < s*u)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < x+y) (room : 2*(x+y) ≤ d)
    (total : s+u = (x+y)*d^2) (above : s ≤ x*d^2 + R*d) (below : x*d^2 ≤ s + R*d)
    (hr : 0 ≤ R) (hp : 0 ≤ p) (charge : 2*p + R ≤ C)
    (lo : 0 ≤ τ) (hi : τ ≤ 1) (small : C/(s*u) ≤ 2*τ/d^4) :
    0 < x*y ∧ p/(x*y) ≤ τ ∧ (R = 0 ∨ p/(x*y) < τ) := by
  have hd : 0 < d := by linarith
  have dp : 0 < d^4 := by positivity
  have cap := (div_le_div_iff₀ hs dp).mp small
  have bound := (mul_le_mul_of_nonneg_right charge dp.le).trans cap
  rcases hr.eq_or_lt with hr0|hr'
  · have he : R = 0 := hr0.symm
    have s0 : s = x*d^2 := by rw [he,zero_mul] at above below; linarith
    have u0 : u = y*d^2 := by rw [add_mul] at total; linarith
    have factor : s*u = x*y*d^4 := by rw [s0,u0]; ring
    have pos : 0 < x*y := pos_of_mul_pos_left (factor ▸ hs) dp.le
    rw [factor,he] at bound
    refine ⟨pos, (div_le_iff₀ pos).mpr ?_,Or.inl he⟩
    apply le_of_mul_le_mul_right _ dp
    linarith only [bound]
  · have bill := pair_price hx hy ht room total above below hr'
    have tp : 0 < τ := by
      by_contra! hn
      have hpos := mul_pos (by linarith : 0 < 2*p+R) dp
      have hneg := mul_nonpos_of_nonpos_of_nonneg (by linarith : 2*τ ≤ 0) hs.le
      linarith
    have cost := mul_lt_mul_of_pos_left bill tp
    have chargeR := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ R*d^4)
    have strict : p < τ*(x*y) := by
      apply lt_of_mul_lt_mul_right _ dp.le
      linarith only [bound,cost,chargeR]
    have pos : 0 < x*y := pos_of_mul_pos_right (hp.trans_lt strict) lo
    have achieved := (div_lt_iff₀ pos).mpr strict
    exact ⟨pos,achieved.le,Or.inr achieved⟩

#print axioms move_one
#print axioms pair_price
#print axioms sparse_price
end MinimumBisection.Cubic

/-! Sparse and balanced inverse statements for Note 185's actual clouds. -/

noncomputable section
namespace MinimumBisection.Cubic
open Finset
variable {V : Type} [Fintype V] {t : ℕ}
    {next : Equiv.Perm (Index V t)} {G : SimpleGraph V}

theorem density [DecidableEq V] (P : SimpleGraph V) [DecidableRel P.Adj] (T : Finset V) :
    P.edgeDensity T Tᶜ = (P.cutSize T : ℚ) / (#T * (#Tᶜ : ℚ)) := by
  rw [SimpleGraph.cutSize_eq_card_interedges]
  rfl

open Classical in
theorem lift_cards (T : Finset V) :
    let U : Finset (Node V t) := (T ×ˢ univ) ×ˢ univ
    #U = #T * Fintype.card (Index V t)^2 ∧
    #Uᶜ = #Tᶜ * Fintype.card (Index V t)^2 := by
  classical
  dsimp only
  have eq : ((T ×ˢ (univ : Finset (Index V t))) ×ˢ (univ : Finset (Index V t)))ᶜ =
      (Tᶜ ×ˢ univ) ×ˢ univ := by ext; simp
  rw [eq]
  simp [pow_two,mul_assoc]

open Classical in
theorem IsLongCycle.sparse_lift (h : IsLongCycle next) (T : Finset V) :
    let U : Finset (Node V t) := (T ×ˢ univ) ×ˢ univ
    (clouds G next).edgeDensity U Uᶜ =
      2 * G.edgeDensity T Tᶜ / (Fintype.card (Index V t) : ℚ)^4 := by
  dsimp only
  obtain ⟨left,right⟩ := lift_cards (t:=t) T
  rw [density,density,h.cutSize_whole,left,right]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

open Classical in
theorem IsLongCycle.sparse_round (h : IsLongCycle next) (v : 2 ≤ Fintype.card V)
    {S : Finset (Node V t)} (proper : 0 < #S * #Sᶜ) {τ : ℚ} (lo : 0 ≤ τ) (hi : τ ≤ 1)
    (cheap : (clouds G next).edgeDensity S Sᶜ ≤ 2 * τ / (Fintype.card (Index V t) : ℚ)^4) :
    ∃ T : Finset V, 0 < #T * #Tᶜ ∧ G.edgeDensity T Tᶜ ≤ τ ∧
      (S = (T ×ˢ univ) ×ˢ univ ∨ G.edgeDensity T Tᶜ < τ) := by
  obtain ⟨T,R,cost,upper,lower,whole,_⟩ := h.priced (G:=G) S
  have ht : 0 < #T + #Tᶜ := by rw [card_add_card_compl]; omega
  have room : 2 * (#T + #Tᶜ) ≤ Fintype.card (Index V t) := by
    rw [card_add_card_compl]; simp [Index]; omega
  have total : #S + #Sᶜ = (#T + #Tᶜ)*Fintype.card (Index V t)^2 := by
    rw [card_add_card_compl, card_add_card_compl]
    simp only [Node,Fintype.card_prod,pow_two,mul_assoc]
  rw [density] at cheap
  obtain ⟨tp,base,strict⟩ := sparse_price (s:=#S) (u:=#Sᶜ) (x:=#T) (y:=#Tᶜ)
    (R:=R) (p:=G.cutSize T) (d:=Fintype.card (Index V t))
    (by exact_mod_cast proper) (by positivity) (by positivity) (by exact_mod_cast ht)
    (by exact_mod_cast room) (by exact_mod_cast total) (by exact_mod_cast upper)
    (by exact_mod_cast lower) (by positivity) (by positivity) (by exact_mod_cast cost)
    lo hi cheap
  refine ⟨T,by exact_mod_cast tp,by rwa [density],?_⟩
  exact strict.imp (fun z => whole (by exact_mod_cast z)) (fun e => by rwa [density])

theorem IsLongCycle.balanced_round (h : IsLongCycle next)
    {S : Finset (Node V t)} (balanced : 2 * #S = Fintype.card (Node V t))
    (small : 2 * (clouds G next).cutSize S < Fintype.card (Index V t)) :
    ∃ T : Finset V, 2 * #T = Fintype.card V ∧ 2 * G.cutSize T ≤ (clouds G next).cutSize S ∧
      (S = (T ×ˢ univ) ×ˢ univ ∨ 2 * G.cutSize T < (clouds G next).cutSize S) := by
  obtain ⟨T,R,cost,upper,lower,whole,_⟩ := h.priced (G:=G) S
  rw [Fintype.card_prod,Fintype.card_prod V] at balanced
  generalize Fintype.card (Index V t) = d at *
  have light : 2*R*d < d*d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have compare {a b : ℕ} (h' : a * (d*d) < (b+1) * (d*d)) : a ≤ b :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h')
  refine ⟨T,le_antisymm (compare (by linarith)) (compare (by linarith)),by omega,?_⟩
  exact or_iff_not_imp_left.mpr fun ne => by have := mt whole ne; omega

#print axioms density
#print axioms lift_cards
#print axioms IsLongCycle.sparse_lift
#print axioms IsLongCycle.sparse_round
#print axioms IsLongCycle.balanced_round
end MinimumBisection.Cubic
end

/-! Exact rational margins. The cost estimates for the old graph and the bound
on its denominator are explicit hypotheses, justified in the report. -/

namespace MinimumBisection.Cubic

/-- A qualifying cubic bisection is small enough for balanced rounding. -/
theorem within {v b C : ℕ} (cheap : (C:ℚ) ≤ (1+1/2^89)*(2*b)) :
    2*C < (v+(4*b+2))*2 := by
  have cap : (C:ℚ) ≤ 4*b := by linarith [show (0:ℚ) ≤ b by positivity]
  have nat : C ≤ 4*b := by exact_mod_cast cap
  omega

theorem balanced_slack {b J p R C : ℚ} (budget : b < 2^24*J)
    (lower : b-J/(4*2^63) ≤ p) (cost : 2*p+R ≤ C)
    (qualifies : C ≤ (1+1/2^89)*(2*b)) : R < J/2^63 := by
  linarith

/-- H = 2 k² + honestCost, M = m B, τ = (1 + 2⁻⁹³) b'. -/
theorem sparse_scale {J M H : ℚ} (hj : 1 ≤ J) (hm : 2^110 * J ≤ M)
    (hh : H < 2^27) :
    (1+1/2^93) * (H*J / (3*M/2)^2) < 1/8 := by
  have m1 : 1 ≤ M := by linarith
  have sq : M ≤ M^2 := by nlinarith
  rw [← mul_div_assoc]
  have mp : 0 < M := by linarith
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [mul_lt_mul_of_pos_right hh (by linarith : 0 < J),hm,sq,hj]

theorem sparse_excess {s u x y d R p C τ : ℚ} (hs : 0 < s*u)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < x+y) (room : 2*(x+y) ≤ d)
    (total : s+u = (x+y)*d^2) (above : s ≤ x*d^2 + R*d) (below : x*d^2 ≤ s + R*d)
    (hr : 0 ≤ R) (cost : 2*p+R ≤ C) (lo : 0 ≤ τ) (small : C/(s*u) ≤ 2*τ/d^4) :
    2*p + (1-τ)*R ≤ 2*τ*(x*y) := by
  have hd : 0 < d := by linarith
  have dp : 0 < d^4 := by positivity
  have cap := (div_le_div_iff₀ hs dp).mp small
  have paid := (mul_le_mul_of_nonneg_right cost dp.le).trans cap
  have bill : 2*(s*u) ≤ d^4 * (2*(x*y)+R) := by
    rcases hr.eq_or_lt with h|h
    · have s0 : s = x*d^2 := by rw [← h,zero_mul] at above below; linarith
      have u0 : u = y*d^2 := by rw [add_mul] at total; linarith
      rw [s0,u0,← h]
      exact le_of_eq (by ring)
    · exact (pair_price hx hy ht room total above below h).le
  apply le_of_mul_le_mul_right _ dp
  linarith only [paid,mul_le_mul_of_nonneg_left bill lo]

/-- e is the squared mean of the variable signs, not a balance assumption. -/
theorem sparse_slack {J H e p R τ A : ℚ} (hj : 0 < J) (hr : 0 ≤ R) (he : 0 ≤ e)
    (base : 2*5610^2 ≤ H) (cap : H < 2^27) (tau : τ ≤ 1/8)
    (denominator : τ*A ≤ (1+1/2^93)*H*J*(1-e/9+1/2^96))
    (lower : J*(H-1/(4*2^63)-5610^2*e/8) ≤ p)
    (paid : 2*p+(1-τ)*R ≤ 2*τ*A) : R < J/2^63 := by
  have mix := mul_nonneg hj.le he
  have left := mul_le_mul_of_nonneg_right base mix
  have right := mul_lt_mul_of_pos_right cap hj
  have moved := mul_le_mul_of_nonneg_right tau hr
  linarith only [mix,left,right,moved,denominator,lower,paid,hj]

theorem majority_size {J R q : ℕ} (slack : (R:ℚ) < J/2^63)
    (many : J ≤ q*2^62) : 2*R < q := by
  have rel : (2:ℚ)*R < q := by
    have mq : (J:ℚ) ≤ q*2^62 := by exact_mod_cast many
    linarith
  exact_mod_cast rel

#print axioms within
#print axioms balanced_slack
#print axioms sparse_scale
#print axioms sparse_excess
#print axioms sparse_slack
#print axioms majority_size
end MinimumBisection.Cubic

namespace MinimumBisection.Cubic

/-- The contribution of the affine rows, ignoring the other nonnegative rows. -/
theorem affine_floor : (2:ℚ)^18 < (390/512) * ((1020/2)^2 + 1020*1019/8) := by
  norm_num

/-- Moving two nodes per query costs at most six edges. -/
theorem disguise {q J b H d : ℚ} (hj : 0 < J) (enough : J ≤ d)
    (small : q*2^73 ≤ J) (hb : 2^18 * J ≤ b) (hh : 2*5610^2 ≤ H) :
    2*b+6*q ≤ (1+1/2^89)*(2*b) ∧
    2*(H*J)+6*q ≤ (1+1/2^93)*(2*(H*J)) ∧ 4*q < d := by
  have hjh := mul_le_mul_of_nonneg_right hh hj.le
  constructor
  · linarith
  constructor <;> linarith

#print axioms affine_floor
#print axioms disguise
end MinimumBisection.Cubic
