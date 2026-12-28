import LovaszSchrijver.Circuits.ToNodes

/-! # Finite simulation of monotone linear programming circuits
This file checks the extension to unreachable pairs and the complete LP replacement.
The last section proves the single-gate premise used by the circuit induction. -/

/-! ## Global monotonicity and the two-port witness -/

noncomputable section
namespace LSLowerBound.Saturate176
open Filter

abbrev Pair := EReal × EReal

/-- A global output map. Both its inputs and its outputs are viewed in EReal. -/
def sat (L : ℝ) (z : EReal) : EReal := max (↑(-L)) (min (↑L) z)

def decode (L : ℝ) (t : EReal) : EReal :=
  if t ≤ ↑(-L) then ⊥ else if ↑L ≤ t then ⊤ else t

theorem sat_mono (L : ℝ) : Monotone (sat L) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem sat_finite (L : ℝ) (z : EReal) : ⊥ < sat L z ∧ sat L z < ⊤ :=
  ⟨(EReal.bot_lt_coe _).trans_le (le_max_left _ _),
    max_lt (EReal.coe_lt_top _) ((min_le_left _ _).trans_lt (EReal.coe_lt_top _))⟩

theorem decode_mono (L : ℝ) : Monotone (decode L) := by
  intro a b h
  unfold decode
  split_ifs with ha hb hc hd <;> first | exact bot_le | exact le_top | exact h | order

def translated (L : ℝ) (g : Pair → EReal) (p : Pair) : EReal :=
  sat L (g (decode L p.1, decode L p.2))

theorem translated_mono (L : ℝ) {g : Pair → EReal} (hg : Monotone g) :
    Monotone (translated L g) :=
  fun _ _ h => sat_mono L (hg ⟨decode_mono L h.1, decode_mono L h.2⟩)

def enc (L : ℝ) (z : EReal) : EReal := ↑(clip L z)

/-- Only values that actually occur are required to satisfy these identities. -/
theorem eventually_exact (z : EReal) :
    ∀ᶠ L : ℝ in atTop, sat L z = enc L z ∧ decode L (enc L z) = z := by
  cases z with
  | bot =>
    filter_upwards with L
    simp [sat, enc, decode]
  | top =>
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have h : -L < L := by linarith
    have he := EReal.coe_lt_coe_iff.mpr h
    constructor
    · rw [sat, enc, clip_top, min_eq_left le_top, max_eq_right he.le]
    · rw [enc, clip_top, decode, ite_eq_right he.not_ge, ite_eq_left le_rfl]
  | coe r =>
    filter_upwards [eventually_gt_atTop (-r), eventually_gt_atTop r] with L ha hb
    have h : -L < r := by linarith
    have he := EReal.coe_lt_coe_iff.mpr h
    have hf := EReal.coe_lt_coe_iff.mpr hb
    constructor
    · rw [sat, enc, clip_coe, min_eq_right hf.le, max_eq_right he.le]
    · rw [enc, clip_coe, decode, ite_eq_right he.not_ge, ite_eq_right hf.not_ge]

theorem eventually_simulates (g : Pair → EReal) (a b : EReal) :
    ∀ᶠ L : ℝ in atTop, translated L g (enc L a, enc L b) = enc L (g (a,b)) := by
  filter_upwards [eventually_exact a, eventually_exact b, eventually_exact (g (a,b))] with L ha hb hc
  exact (congrArg (sat L ∘ g) (Prod.ext ha.2 hb.2)).trans hc.1

/-- One source wire used twice. -/
def exampleFn (H : ℝ) (p : Pair) : EReal :=
  if p.1 ≤ 0 then 0 else if p.2 < 1 then ↑H else ⊤

theorem example_mono {H : ℝ} (hH : 0 ≤ H) : Monotone (exampleFn H) := by
  intro a b h
  have x := h.1
  have y := h.2
  have h0 : (0 : EReal) ≤ ↑H := by exact_mod_cast hH
  unfold exampleFn
  split_ifs <;> first | exact le_rfl | exact le_top | exact h0 | order

def toy (H : ℝ) (hH : 0 ≤ H) : Circuit Unit 2 :=
  .snoc (.snoc .nil (.input ())) (.real (exampleFn H) (example_mono hH) 0 0)

theorem reachable {H : ℝ} (hH : 0 ≤ H) (x : Unit → Bool) :
    (toy H hH).eval x 0 = (if x () then 1 else 0) ∧
    (toy H hH).eval x 1 = (if x () then ⊤ else 0) := by
  change (if x () then (1 : EReal) else 0) = _ ∧
    exampleFn H ((if x () then 1 else 0), (if x () then 1 else 0)) = _
  cases h : x () <;> simp [exampleFn]

def literal (L H : ℝ) (d₁ d₂ : EReal → EReal) (p : Pair) : EReal :=
  enc L (exampleFn H (d₁ p.1, d₂ p.2))

theorem literal_reachable (L H : ℝ) (d₁ d₂ : EReal → EReal)
    (h₀ : d₁ 0 = 0) (h₁ : d₁ 1 = 1) (h₂ : d₂ 1 = 1) (b : Bool) :
    let a : EReal := if b then 1 else 0
    literal L H d₁ d₂ (a,a) = enc L (exampleFn H (a,a)) := by
  cases b <;> simp [literal, exampleFn, h₀, h₁, h₂]

/-- The failure is independent of how the decoders act on other values. -/
theorem literal_failure {L H : ℝ} (h : L < H) (d₁ d₂ : EReal → EReal)
    (h₁ : d₁ 1 = 1) (h₂ : d₂ 1 = 1) (h₀ : d₂ 0 = 0) :
    ¬ Monotone (literal L H d₁ d₂) := by
  intro m
  have bad := m (show ((1,0) : Pair) ≤ (1,1) from ⟨le_rfl, zero_le_one⟩)
  have pos : (0 : EReal) < 1 := zero_lt_one
  exact h.not_ge (by simpa [literal, enc, exampleFn, h₁, h₂, h₀, pos.not_ge] using bad)

theorem toy_failure :
    ¬ Monotone (literal 3 10 (decode 3) (decode 3)) := by
  have small : (↑(-(3:ℝ)) : EReal) < 0 := by exact_mod_cast (show -(3:ℝ) < 0 by norm_num)
  have big : (1 : EReal) < ↑(3:ℝ) := by exact_mod_cast (show (1:ℝ) < 3 by norm_num)
  have one : decode 3 1 = 1 := by
    rw [decode, ite_eq_right (small.trans zero_lt_one).not_ge, ite_eq_right big.not_ge]
  have zero : decode 3 0 = 0 := by
    rw [decode, ite_eq_right small.not_ge, ite_eq_right (zero_lt_one.trans big).not_ge]
  exact literal_failure (by norm_num) _ _ one one zero

/-- A separate extension for the one-dimensional LP score. Equal targets may
come from different scores. The first of the two input ports suffices. -/
theorem recoder {I : Type} [Finite I] (scores targets : I → EReal)
    (order : ∀ i j, targets i < targets j → scores i < scores j)
    (finite : ∀ i, ∃ t : ℝ, targets i = ↑t) :
    ∃ f : Pair → EReal, Monotone f ∧ (∀ i, f (scores i, scores i) = targets i) ∧
      ∀ p, ⊥ < f p ∧ f p < ⊤ := by
  choose t ht using finite
  obtain ⟨lo, hlo⟩ := Finite.exists_ge t
  obtain ⟨hi, hhi⟩ := Finite.exists_le t
  let S (p : Pair) := insert (↑lo : EReal) {v : EReal | ∃ i, scores i ≤ p.1 ∧ v = targets i}
  refine ⟨fun p => sSup (S p), fun a b h => sSup_le_sSup ?_, fun i => ?_, fun p => ?_⟩
  · rintro x (rfl | ⟨i, hx, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Or.inr ⟨i, hx.trans h.1, rfl⟩
  · refine le_antisymm (sSup_le ?_) (le_sSup (Or.inr ⟨i, le_rfl, rfl⟩))
    rintro x (rfl | ⟨j, hj, rfl⟩)
    · rw [ht i]
      exact EReal.coe_le_coe_iff.mpr (hlo i)
    · exact le_of_not_gt fun gt => (order i j gt).not_ge hj
  · have low : (lo : EReal) ≤ sSup (S p) := le_sSup (Set.mem_insert _ _)
    have high : sSup (S p) ≤ (↑(max lo hi) : EReal) := by
      refine sSup_le ?_
      rintro x (rfl | ⟨i, _, rfl⟩)
      · exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
      · rw [ht i]
        exact EReal.coe_le_coe_iff.mpr ((hhi i).trans (le_max_right _ _))
    exact ⟨(EReal.bot_lt_coe _).trans_le low, high.trans_lt (EReal.coe_lt_top _)⟩

#print axioms sat_mono
#print axioms sat_finite
#print axioms decode_mono
#print axioms translated_mono
#print axioms eventually_exact
#print axioms eventually_simulates
#print axioms example_mono
#print axioms reachable
#print axioms literal_reachable
#print axioms literal_failure
#print axioms toy_failure
#print axioms recoder
end LSLowerBound.Saturate176
end

/-! ## Circuit induction given one maximization lemma -/

noncomputable section
namespace LSLowerBound.Saturate176
open Filter
variable {I ι : Type} {k m n : ℕ}

/-- The ordinary finite LP is feasible and its optimizing variables are bounded.
For a minimum we apply this to the signed transpose on negated inputs. -/
def Boxed (P : Program k) (w : Fin k → EReal) : Prop :=
  ∃ r : Fin k → ℝ, (∀ j, w j = ↑(r j)) ∧
    (∃ p, P.Feasible r p) ∧ (∃ H : ℝ, ∀ p, P.Feasible r p → ∀ j, p j ≤ H) ∧
    ∃ z : ℝ, P.maximum w = ↑z

/-- The exact interface supplied by the written box-and-penalty argument.
Only a single maximization gate is assumed here. -/
def ScoreLemma (I : Type) : Prop :=
  ∀ {k : ℕ} (P : Program k) (w : I → Fin k → EReal), ∀ᶠ L : ℝ in atTop,
    ∃ Q : Program k, Q.constraints = P.constraints + P.unknowns + k + 1 ∧
      Q.unknowns = P.unknowns + 1 ∧ (∀ i, Boxed Q (enc L ∘ w i)) ∧
      ∀ i j, P.maximum (w i) < P.maximum (w j) →
        Q.maximum (enc L ∘ w i) < Q.maximum (enc L ∘ w j)

def terms : Gate ι m → ℕ
  | .maximize (k := r) P _ | .minimize (k := r) P _ => P.constraints + P.unknowns + 2*r
  | _ => 0

def safe (v : Fin m → EReal) : Gate ι m → Prop
  | .maximize P wires => Boxed P (v ∘ wires)
  | .minimize P wires => Boxed P.dual (fun j => -v (wires j))
  | .input _ => True
  | .const z => ⊥ < z ∧ z < ⊤
  | .real f _ _ _ => ∀ p, ⊥ < f p ∧ f p < ⊤

def checked (B : ℕ) (x : ι → Bool) : ∀ {m}, Circuit ι m → Prop
  | _, .nil => True
  | _, .snoc C g => checked B x C ∧ terms g ≤ B ∧ safe (C.eval x) g

theorem dual_dual (P : Program k) : P.dual.dual = P := by
  cases P
  simp [Program.dual]
  exact ⟨neg_neg _, neg_neg _, neg_neg _⟩

theorem minimum_dual (P : Program k) (w : Fin k → EReal) :
    P.dual.minimum w = -P.maximum (fun j => -w j) := by
  simpa only [dual_dual, neg_neg] using (congrArg Neg.neg (P.dual.maximum_dual w)).symm

theorem enc_neg (L : ℝ) (z : EReal) : enc L (-z) = -enc L z := by
  simp [enc]

variable [Finite I]

/-- Replacement step. We allow every renaming of the original earlier wires.
The second case appends one real gate fed the LP score twice. -/
theorem gate_step (lp : ScoreLemma I) (x : I → ι → Bool) (w : I → Fin m → EReal) (g : Gate ι m) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℕ} (ρ : Fin m → Fin n) (v : I → Fin n → EReal),
      (∀ i j, v i (ρ j) = enc L (w i j)) →
      ∃ g' : Gate ι n, terms g' ≤ 3*g.size ∧ (∀ i, safe (v i) g') ∧
        ((g'.size ≤ 4*g.size ∧ ∀ i, g'.eval (x i) (v i) = enc L (g.eval (x i) (w i))) ∨
         (g'.size + 1 ≤ 4*g.size ∧ ∃ f : Pair → EReal, Monotone f ∧
          (∀ p, ⊥ < f p ∧ f p < ⊤) ∧ ∀ i,
            let t := g'.eval (x i) (v i)
            f (t,t) = enc L (g.eval (x i) (w i)))) := by
  cases g with
  | input a =>
    refine .of_forall fun L {_} _ _ _ => ⟨.input a, by simp [terms], fun _ => trivial,
      Or.inl ⟨by simp [Gate.size], fun i => ?_⟩⟩
    cases h : x i a <;> simp [Gate.eval, h, enc]
  | const c =>
    exact .of_forall fun L {_} _ _ _ => ⟨.const (enc L c), by simp [terms],
      fun _ => ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩,
      Or.inl ⟨by simp [Gate.size], fun _ => rfl⟩⟩
  | real f hf a b =>
    filter_upwards [eventually_all.mpr fun i => eventually_simulates f (w i a) (w i b)] with L h
    intro n ρ v same
    refine ⟨.real (translated L f) (translated_mono L hf) (ρ a) (ρ b), by simp [terms],
      fun _ _ => sat_finite L _, Or.inl ⟨by simp [Gate.size], fun i => ?_⟩⟩
    simp only [Gate.eval, same]
    exact h i
  | maximize P wires =>
    let u := fun i => w i ∘ wires
    filter_upwards [lp P u, eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_clip_lt_iff (P.maximum (u i)) (P.maximum (u j))] with L h hc
    obtain ⟨Q, a, b, box, ord⟩ := h
    intro n ρ v same
    have inputs (i : I) : v i ∘ (ρ ∘ wires) = enc L ∘ u i := funext fun j => same i (wires j)
    obtain ⟨f, hf, eval, fin⟩ := recoder (fun i => Q.maximum (enc L ∘ u i))
      (fun i => enc L (P.maximum (u i)))
      (fun i j lt => ord i j ((hc i j).mp (EReal.coe_lt_coe_iff.mp lt))) (fun _ => ⟨_, rfl⟩)
    refine ⟨.maximize Q (ρ ∘ wires), ?_, fun i => ?_, Or.inr ⟨?_, f, hf, fin, fun i => ?_⟩⟩
    · simp only [terms, Gate.size]; omega
    · simp only [safe, inputs]; exact box i
    · simp only [Gate.size]; omega
    · simp only [Gate.eval, inputs]; exact eval i
  | minimize P wires =>
    let u := fun i j => -w i (wires j)
    filter_upwards [lp P.dual u, eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_clip_lt_iff (P.minimum (w i ∘ wires)) (P.minimum (w j ∘ wires))] with L h hc
    obtain ⟨Q, a, b, box, ord⟩ := h
    intro n ρ v same
    have inputs (i : I) : (fun j => -v i (ρ (wires j))) = enc L ∘ u i := by
      funext j
      simp only [Function.comp_apply, u, enc_neg, same]
    have scores (i : I) : Q.dual.minimum (v i ∘ (ρ ∘ wires)) = -Q.maximum (enc L ∘ u i) := by
      rw [minimum_dual]
      exact congrArg (fun z => -Q.maximum z) (inputs i)
    have source (i : I) : P.dual.maximum (u i) = -P.minimum (w i ∘ wires) := P.maximum_dual _
    obtain ⟨f, hf, eval, fin⟩ := recoder (fun i => -Q.maximum (enc L ∘ u i))
      (fun i => enc L (P.minimum (w i ∘ wires))) (by
        intro i j lt
        have orig := (hc i j).mp (EReal.coe_lt_coe_iff.mp lt)
        apply EReal.neg_lt_neg_iff.mpr
        apply ord
        rw [source, source, EReal.neg_lt_neg_iff]
        exact orig) (fun _ => ⟨_, rfl⟩)
    change Q.constraints = P.unknowns + P.constraints + _ + 1 at a
    change Q.unknowns = P.constraints + 1 at b
    refine ⟨.minimize Q.dual (ρ ∘ wires), ?_, fun i => ?_, Or.inr ⟨?_, f, hf, fin, fun i => ?_⟩⟩
    · simp only [terms, Gate.size, Program.dual]; omega
    · simp only [safe, dual_dual, Function.comp_apply]
      rw [inputs]
      exact box i
    · simp only [Gate.size, Program.dual]; omega
    · simp only [Gate.eval, scores]; exact eval i

/-- One shared copy of each gate, with at most one additional real recoder.
Every old wire is tracked and the last wire remains the last wire. -/
theorem compile (lp : ScoreLemma I) (x : I → ι → Bool) (C : Circuit ι m)
    (B : ℕ) (budget : 3*C.size ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∃ (n : ℕ) (D : Circuit ι n) (ρ : Fin m → Fin n),
      n ≤ 2*m ∧ D.size ≤ 4*C.size ∧ (∀ i, checked B (x i) D) ∧
      (∀ j, j.val + 1 = m → (ρ j).val + 1 = n) ∧
      ∀ i j, D.eval (x i) (ρ j) = enc L (C.eval (x i) j) := by
  induction C with
  | nil =>
    exact .of_forall fun _ => ⟨0, .nil, id, le_rfl, le_rfl, fun _ => trivial,
      fun j => j.elim0, fun _ j => j.elim0⟩
  | @snoc m C g ih =>
    rw [Circuit.size] at budget
    filter_upwards [ih (by omega), gate_step lp x (fun i => C.eval (x i)) g] with L pref step
    obtain ⟨n, D, ρ, length, size, cert, _, same⟩ := pref
    obtain ⟨g', small, ok, single | pair⟩ := step ρ (fun i => D.eval (x i)) same
    · obtain ⟨cost, matchGate⟩ := single
      refine ⟨n+1, D.snoc g', Fin.lastCases (Fin.last n) (fun j => (ρ j).castSucc), by omega,
        ?_, fun i => ⟨cert i, by omega, ok i⟩, ?_, fun i => ?_⟩
      · simp only [Circuit.size]; omega
      · refine Fin.lastCases (fun _ => ?_) (fun j hj => ?_)
        · simp
        · simp only [Fin.val_castSucc] at hj
          omega
      · refine Fin.lastCases ?_ (fun j => ?_)
        · simpa [Circuit.eval] using matchGate i
        · simpa [Circuit.eval] using same i j
    · obtain ⟨cost, f, hf, fin, matchGate⟩ := pair
      let h : Gate ι (n+1) := .real f hf (Fin.last n) (Fin.last n)
      refine ⟨n+2, (D.snoc g').snoc h,
        Fin.lastCases (Fin.last (n+1)) (fun j => (ρ j).castSucc.castSucc), by omega,
        ?_, fun i => ⟨⟨cert i, by omega, ok i⟩, by simp [terms, h], fin⟩, ?_, fun i => ?_⟩
      · change D.size + g'.size + 1 ≤ 4*(C.size + g.size)
        omega
      · refine Fin.lastCases (fun _ => ?_) (fun j hj => ?_)
        · simp
        · simp only [Fin.val_castSucc] at hj
          omega
      · refine Fin.lastCases ?_ (fun j => ?_)
        · simpa [Circuit.eval, Gate.eval, h] using matchGate i
        · simpa [Circuit.eval] using same i j

/-- Preservation of the exact source predicate for the whole Boolean cube. -/
theorem separation [Finite ι] (lp : ScoreLemma (ι → Bool)) (C : Circuit ι (m+1))
    (f : (ι → Bool) → Bool) (h : C.Separates f) :
    ∃ (n : ℕ) (D : Circuit ι (n+1)), n+1 ≤ 2*(m+1) ∧ D.size ≤ 4*C.size ∧
      (∀ x, checked (3*C.size) x D) ∧ D.Separates f := by
  have hc : ∀ᶠ L : ℝ in atTop, ∀ x y,
      clip L (C.eval y (Fin.last m)) < clip L (C.eval x (Fin.last m)) ↔
      C.eval y (Fin.last m) < C.eval x (Fin.last m) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_clip_lt_iff _ _
  obtain ⟨L, ⟨n, D, ρ, len, size, cert, last, same⟩, ord⟩ :=
    ((compile lp id C (3*C.size) le_rfl).and hc).exists
  cases n with
  | zero => exact (ρ (Fin.last m)).elim0
  | succ n =>
    have tail : ρ (Fin.last m) = Fin.last n := Fin.ext (Nat.succ.inj (last _ rfl))
    refine ⟨n, D, len, size, cert, fun x y hx hy => ?_⟩
    simp only [id_eq] at same
    rw [← tail, same, same]
    exact EReal.coe_lt_coe_iff.mpr ((ord x y).mpr (h x y hx hy))

#print axioms dual_dual
#print axioms minimum_dual
#print axioms enc_neg
#print axioms gate_step
#print axioms compile
#print axioms separation
end LSLowerBound.Saturate176
end

/-! ## A uniform penalty from Farkas certificates -/

noncomputable section
namespace LSLowerBound.Saturate176
open Matrix Filter Finset
variable {k a b : ℕ}

/-- Scalar price whenever a nonnegative slack is uniformly bounded away from zero. -/
theorem price_gap (M d r : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ v s : ℝ, 0 ≤ s → v ≤ M → 1 ≤ r*s → v - K*s ≤ d := by
  let T := max (M-d) 0
  filter_upwards [eventually_ge_atTop (T*r)] with K hk v s hs hv hr
  have n : 0 ≤ T := le_max_right _ _
  have t : M-d ≤ T := le_max_left _ _
  have e := mul_le_mul_of_nonneg_left hr n
  have f := mul_le_mul_of_nonneg_right hk hs
  nlinarith only [hv, t, e, f]

/-- A Farkas multiplier controls the objective even under a uniform row relaxation. -/
theorem lax_dual (A : Matrix (Fin a) (Fin b) ℝ) (b₀ q : Fin a → ℝ)
    (c p : Fin b → ℝ) (s : ℝ) (hq : 0 ≤ q) (hc : c ≤ q ᵥ* A) (hp : 0 ≤ p)
    (row : ∀ i, (A *ᵥ p) i ≤ b₀ i + s) :
    c ⬝ᵥ p ≤ q ⬝ᵥ b₀ + (∑ i, q i)*s := by
  have le : A *ᵥ p ≤ b₀ + fun _ => s := row
  refine (dotProduct_le_dotProduct_of_nonneg_right hc hp).trans ?_
  rw [← dotProduct_mulVec]
  refine (dotProduct_le_dotProduct_of_nonneg_left le hq).trans_eq ?_
  rw [dotProduct_add]
  exact congrArg (q ⬝ᵥ b₀ + ·) (Finset.sum_mul ..).symm

/-- No assumption that the unrelaxed constraints are feasible. -/
theorem price_rows (A : Matrix (Fin a) (Fin b) ℝ) (b₀ : Fin a → ℝ) (c : Fin b → ℝ)
    (M d : ℝ) (bound : ∀ p, 0 ≤ p → A *ᵥ p ≤ b₀ → c ⬝ᵥ p ≤ d) :
    ∀ᶠ K : ℝ in atTop, ∀ (p : Fin b → ℝ) (s : ℝ), 0 ≤ s → 0 ≤ p →
      (∀ i, (A *ᵥ p) i ≤ b₀ i + s) → c ⬝ᵥ p ≤ M → c ⬝ᵥ p - K*s ≤ d := by
  rcases farkas_le_nonneg A b₀ with feasible | ⟨q, hq, hA, neg⟩
  · obtain ⟨q, hq, hc, hd⟩ := farkas_implied_nonneg A b₀ c d feasible bound
    filter_upwards [eventually_ge_atTop (∑ i, q i)] with K hK p s hs hp row _
    linarith only [hd, lax_dual A b₀ q c p s hq hc hp row, mul_le_mul_of_nonneg_right hK hs]
  · filter_upwards [price_gap M d ((∑ i, q i) / -(q ⬝ᵥ b₀))] with K price p s hs hp row hM
    apply price _ _ hs hM
    rw [div_mul_eq_mul_div, le_div_iff₀ (neg_pos.mpr neg)]
    have cert := lax_dual A b₀ q 0 p s hq hA hp row
    rw [zero_dotProduct] at cert
    linarith only [cert]

/-- A bound on the unpenalized objective over a componentwise box. -/
def ceiling (c : Fin b → ℝ) (H : ℝ) : ℝ := (fun i => |c i|) ⬝ᵥ (fun _ => H)

theorem ceiling_le (c p : Fin b → ℝ) (H : ℝ) (np : 0 ≤ p) (ub : ∀ i, p i ≤ H) :
    c ⬝ᵥ p ≤ ceiling c H := by
  have le : c ≤ (fun i => |c i|) := fun i => le_abs_self _
  exact (dotProduct_le_dotProduct_of_nonneg_right le np).trans
    (dotProduct_le_dotProduct_of_nonneg_left (show p ≤ (fun _ => H) from ub) (fun _ => abs_nonneg _))

/-- If an input is bottom, the added lower constraint forces slack at least one.
Otherwise a feasible unrelaxed point gives an admissible witness to the true supremum. -/
theorem price_low (P : Program k) (w : Fin k → EReal) (L H : ℝ) (low : P.maximum w ≠ ⊤) :
    let r := fun l => clip L (w l)
    ∀ᶠ K : ℝ in atTop, ∀ (p : Fin P.unknowns → ℝ) (s : ℝ), 0 ≤ s → 0 ≤ p →
      (∀ j, p j ≤ H) → (∀ i, (P.A *ᵥ p) i ≤ (P.b + P.B *ᵥ r) i + s) →
      (∀ j, -s ≤ L-1+r j) → P.objective r p - K*s ≤ clip L (P.maximum w) := by
  intro r
  let c := P.c + P.C *ᵥ r
  by_cases bad : ∃ j, w j = ⊥
  · obtain ⟨j, hj⟩ := bad
    filter_upwards [price_gap (ceiling c H) (clip L (P.maximum w)) 1] with K h p s hs hp ub _ floor
    have z : r j = -L := by simp [r, hj]
    exact h _ _ hs (ceiling_le c p H hp ub) (by linarith only [floor j, z])
  · have h : ∀ p, 0 ≤ p → P.A *ᵥ p ≤ P.b + P.B *ᵥ r → c ⬝ᵥ p ≤ clip L (P.maximum w) := by
      intro p hp feasible
      have below : ∀ j, ↑(r j) ≤ w j := fun j => clip_le L fun bot => bad ⟨j, bot⟩
      exact EReal.coe_le_coe_iff.mp ((P.le_maximum below (p := p) ⟨hp, feasible⟩).trans (le_clip L low))
    filter_upwards [price_rows P.A (P.b + P.B *ᵥ r) c (ceiling c H) _ h] with K hK p s hs hp ub row _
    exact hK p s hs hp row (ceiling_le c p H hp ub)

#print axioms price_gap
#print axioms lax_dual
#print axioms price_rows
#print axioms ceiling_le
#print axioms price_low
end LSLowerBound.Saturate176
end

/-! ## The concrete augmented program and its ordinary feasible set -/

noncomputable section
namespace LSLowerBound.Saturate176
open Matrix Filter
variable {k : ℕ}

/-- The rows are old constraints, box bounds on old variables, lower input tests,
and finally the bound on the added slack. The slack is the first coordinate. -/
abbrev Rows (P : Program k) := Fin P.constraints ⊕ Fin P.unknowns ⊕ Fin k ⊕ Unit

def data (P : Program k) (L H J : ℝ) :
    Rows P → (Fin (P.unknowns+1) → ℝ) × ℝ × (Fin k → ℝ)
  | .inl i => (vecCons (-1) (P.A i), P.b i, P.B i)
  | .inr (.inl j) => (vecCons 0 (Pi.single j 1), H, 0)
  | .inr (.inr (.inl l)) => (vecCons (-1) 0, L-1, Pi.single l 1)
  | .inr (.inr (.inr _)) => (vecCons 1 0, J, 0)

theorem data_nonneg (P : Program k) (L H J : ℝ) (t : Rows P) (j : Fin k) :
    0 ≤ (data P L H J t).2.2 j := by
  rcases t with i | i | l | u
  · exact P.B_nonneg i j
  · exact le_rfl
  · by_cases h : j = l
    · subst j
      simp [data]
    · simp [data, Pi.single_eq_of_ne h]
  · exact le_rfl

abbrev box (P : Program k) (L H J K : ℝ) : Program k where
  constraints := Fintype.card (Rows P)
  unknowns := P.unknowns + 1
  A := of fun i => (data P L H J ((Fintype.equivFin (Rows P)).symm i)).1
  b := fun i => (data P L H J ((Fintype.equivFin (Rows P)).symm i)).2.1
  B := of fun i => (data P L H J ((Fintype.equivFin (Rows P)).symm i)).2.2
  c := vecCons (-K) P.c
  C := of (vecCons (0 : Fin k → ℝ) P.C)
  B_nonneg := fun i j => data_nonneg P L H J ((Fintype.equivFin (Rows P)).symm i) j
  C_nonneg := by
    intro i j
    refine Fin.cases ?_ (fun t => ?_) i
    · exact le_rfl
    · exact P.C_nonneg t j

theorem dimensions (P : Program k) (L H J K : ℝ) :
    (box P L H J K).constraints = P.constraints + P.unknowns + k + 1 ∧
      (box P L H J K).unknowns = P.unknowns + 1 := by
  refine ⟨?_, rfl⟩
  simp [Rows, add_assoc]

theorem objective (P : Program k) (L H J K : ℝ) (w : Fin k → ℝ) (s : ℝ)
    (p : Fin P.unknowns → ℝ) :
    (box P L H J K).objective w (vecCons s p) = P.objective w p - K*s := by
  have eq : (box P L H J K).c + (box P L H J K).C *ᵥ w =
      vecCons (-K) (P.c + P.C *ᵥ w) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change -K + (0 : Fin k → ℝ) ⬝ᵥ w = -K
      rw [zero_dotProduct, add_zero]
    · rfl
  rw [Program.objective, eq, cons_dotProduct_cons, Program.objective]
  ring

theorem feasible (P : Program k) (L H J K : ℝ) (w : Fin k → ℝ) (s : ℝ)
    (p : Fin P.unknowns → ℝ) :
    (box P L H J K).Feasible w (vecCons s p) ↔
      0 ≤ s ∧ 0 ≤ p ∧ (∀ j, p j ≤ H) ∧ (∀ i, (P.A *ᵥ p) i ≤ (P.b + P.B *ᵥ w) i + s) ∧
      (∀ l, -s ≤ L-1+w l) ∧ s ≤ J := by
  let e := Fintype.equivFin (Rows P)
  let Q := box P L H J K
  let R (t : Rows P) := (data P L H J t).1 ⬝ᵥ vecCons s p ≤
    (data P L H J t).2.1 + (data P L H J t).2.2 ⬝ᵥ w
  have rows : Q.A *ᵥ vecCons s p ≤ Q.b + Q.B *ᵥ w ↔ ∀ t, R t := by
    constructor
    · intro h t
      have ht : R (e.symm (e t)) := h (e t)
      rw [Equiv.symm_apply_apply] at ht
      exact ht
    · exact fun h i => h (e.symm i)
  have old (i : Fin P.constraints) :
      R (.inl i) ↔ (P.A *ᵥ p) i ≤ (P.b + P.B *ᵥ w) i + s := by
    change vecCons (-1) (P.A i) ⬝ᵥ vecCons s p ≤ P.b i + P.B i ⬝ᵥ w ↔
      P.A i ⬝ᵥ p ≤ P.b i + P.B i ⬝ᵥ w + s
    rw [cons_dotProduct_cons]
    constructor <;> intro h <;> linarith only [h]
  have cap (j : Fin P.unknowns) : R (.inr (.inl j)) ↔ p j ≤ H := by
    simp [R, data]
  have floor (l : Fin k) : R (.inr (.inr (.inl l))) ↔ -s ≤ L-1+w l := by
    simp [R, data]
  have last (u : Unit) : R (.inr (.inr (.inr u))) ↔ s ≤ J := by
    simp [R, data]
  change (0 ≤ vecCons s p ∧ Q.A *ᵥ vecCons s p ≤ Q.b + Q.B *ᵥ w) ↔ _
  rw [rows]
  constructor
  · rintro ⟨nonneg, h⟩
    exact ⟨nonneg 0, fun j => nonneg j.succ, fun j => (cap j).mp (h _),
      fun i => (old i).mp (h _), fun l => (floor l).mp (h _), (last ()).mp (h _)⟩
  · rintro ⟨hs, hp, ub, row, low, hi⟩
    constructor
    · intro i
      exact Fin.cases hs (fun j => hp j) i
    · rintro (i | j | l | u)
      · exact (old i).mpr (row i)
      · exact (cap j).mpr (ub j)
      · exact (floor l).mpr (low l)
      · exact (last u).mpr hi

/-- A bound for ordinary feasible points also bounds the extended supremum
at a finite vector, since both input coefficient matrices are nonnegative. -/
theorem maximum_le (Q : Program k) (r : Fin k → ℝ) (d : ℝ)
    (h : ∀ p, Q.Feasible r p → Q.objective r p ≤ d) :
    Q.maximum (fun j => ↑(r j)) ≤ ↑d := by
  refine sSup_le ?_
  rintro _ ⟨w, p, le, hp, feas, rfl⟩
  have below : w ≤ r := fun j => EReal.coe_le_coe_iff.mp (le j)
  exact EReal.coe_le_coe_iff.mpr ((Q.objective_mono hp below).trans
    (h p (Q.feasible_mono ⟨hp, feas⟩ below)))

theorem boxed (Q : Program k) (r : Fin k → ℝ) (existsP : ∃ p, Q.Feasible r p)
    (H : ℝ) (ub : ∀ p, Q.Feasible r p → ∀ j, p j ≤ H) :
    Boxed Q (fun j => ↑(r j)) := by
  refine ⟨r, fun _ => rfl, existsP, ⟨H, ub⟩, ?_⟩
  obtain ⟨p, hp⟩ := existsP
  have lower := Q.le_maximum (input := fun j => ↑(r j)) (fun _ => le_rfl) hp
  have upper := maximum_le Q r (ceiling (Q.c + Q.C *ᵥ r) H)
    (fun v hv => ceiling_le _ v H hv.1 (ub v hv))
  exact ⟨_, (EReal.coe_toReal (upper.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le lower).ne').symm⟩

#print axioms data_nonneg
#print axioms dimensions
#print axioms objective
#print axioms feasible
#print axioms maximum_le
#print axioms boxed
end LSLowerBound.Saturate176
end

/-! ## Finite LP replacement and preservation of comparisons -/

noncomputable section
namespace LSLowerBound.Saturate176
open Matrix Filter
variable {I ι : Type} {k m : ℕ}

/-- The true lower assignment's clipped value is an upper bound for all
sufficiently penalized scores, including infeasible original programs. -/
theorem upper_score (P : Program k) (w : Fin k → EReal) (L H J : ℝ)
    (low : P.maximum w ≠ ⊤) :
    ∀ᶠ K : ℝ in atTop, (box P L H J K).maximum (enc L ∘ w) ≤ enc L (P.maximum w) := by
  filter_upwards [price_low P w L H low] with K h
  apply maximum_le (box P L H J K) (clip L ∘ w) (clip L (P.maximum w))
  intro v
  obtain ⟨s, p, rfl⟩ : ∃ (s : ℝ) (p : Fin P.unknowns → ℝ), v = vecCons s p :=
    ⟨_, _, (cons_head_tail v).symm⟩
  rw [feasible, objective]
  rintro ⟨hs, hp, ub, row, floor, _⟩
  exact h p s hs hp ub row floor

theorem fallback (P : Program k) (L H J K : ℝ) (r : Fin k → ℝ)
    (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (rows : ∀ i, -(P.b + P.B *ᵥ r) i ≤ J) (inputs : ∀ l, 1-L-r l ≤ J) :
    Boxed (box P L H J K) (fun j => ↑(r j)) := by
  apply boxed _ r _ (max J H)
  · intro v
    obtain ⟨s, p, rfl⟩ : ∃ (s : ℝ) (p : Fin P.unknowns → ℝ), v = vecCons s p :=
      ⟨_, _, (cons_head_tail v).symm⟩
    rw [feasible]
    rintro ⟨_, _, ub, _, _, hi⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hi.trans (le_max_left _ _)
    · exact (ub j).trans (le_max_right _ _)
  · refine ⟨vecCons J 0, (feasible ..).mpr ⟨hJ, le_rfl, fun _ => hH, ?_, ?_, le_rfl⟩⟩
    · intro i
      rw [mulVec_zero, Pi.zero_apply]
      linarith only [rows i]
    · intro l
      linarith only [inputs l]

/-- Simultaneous finite bounds and one common price for a whole input table. -/
theorem scoreLemma (I : Type) [Finite I] : ScoreLemma I := by
  intro k P w
  filter_upwards [eventually_all.mpr fun i =>
    P.eventually_beats (w i) (fun j => P.maximum (w j))] with L beats
  choose p hp using beats
  let r := fun i => clip L ∘ w i
  obtain ⟨A, hA⟩ := Finite.exists_le fun t : I × Fin P.unknowns => p t.1 t.2
  obtain ⟨B, hB⟩ := Finite.exists_le fun t : I × Fin P.constraints => -(P.b + P.B *ᵥ r t.1) t.2
  obtain ⟨C, hC⟩ := Finite.exists_le fun t : I × Fin k => 1-L-r t.1 t.2
  let H := max 0 A
  let J := max 0 (max B C)
  have many : ∀ᶠ K : ℝ in atTop, ∀ i, P.maximum (w i) ≠ ⊤ →
      (box P L H J K).maximum (enc L ∘ w i) ≤ enc L (P.maximum (w i)) := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : P.maximum (w i) ≠ ⊤
    · exact (upper_score P (w i) L H J h).mono fun _ hk _ => hk
    · exact .of_forall fun _ hn => (h hn).elim
  obtain ⟨K, hk, _⟩ := (many.and (eventually_gt_atTop 0)).exists
  obtain ⟨rows, cols⟩ := dimensions P L H J K
  refine ⟨box P L H J K, rows, cols, fun i => ?_, fun i j lt => ?_⟩
  · apply fallback P L H J K (r i) (le_max_left _ _) (le_max_left _ _)
    · exact fun u => (hB (i,u)).trans ((le_max_left _ C).trans (le_max_right _ _))
    · exact fun l => (hC (i,l)).trans ((le_max_right B _).trans (le_max_right _ _))
  · obtain ⟨feas, low, strict⟩ := hp j i lt
    have pt : (box P L H J K).Feasible (r j) (vecCons 0 (p j)) := by
      refine (feasible ..).mpr ⟨le_rfl, feas.1, fun t => (hA (j,t)).trans (le_max_right _ _),
        fun u => ?_, fun l => ?_, le_max_left _ _⟩
      · rw [add_zero]
        exact feas.2 u
      · change -(0 : ℝ) ≤ L-1+clip L (w j l)
        linarith only [low l]
    have hscore := (box P L H J K).le_maximum (input := enc L ∘ w j)
      (w := r j) (fun _ => le_rfl) pt
    rw [objective, mul_zero, sub_zero] at hscore
    exact (hk i lt.ne_top).trans_lt ((EReal.coe_lt_coe_iff.mpr strict).trans_le hscore)

theorem checked_finite {B : ℕ} {x : ι → Bool} {D : Circuit ι m} (cert : checked B x D) :
    ∀ i, ⊥ < D.eval x i ∧ D.eval x i < ⊤ := by
  induction D with
  | nil => exact fun i => i.elim0
  | snoc C g ih =>
    obtain ⟨prior, _, ok⟩ := cert
    refine Fin.lastCases ?_ (fun j => ?_)
    · simp only [Circuit.eval, Fin.snoc_last]
      cases g with
      | input a =>
        cases hx : x a <;> simp [Gate.eval, hx]
        exact ⟨EReal.bot_lt_coe 1, EReal.coe_lt_top 1⟩
      | const z => exact ok
      | real f _ a b => exact ok _
      | maximize P wires =>
        obtain ⟨_, _, _, _, z, eq⟩ := ok
        rw [Gate.eval, eq]
        exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
      | minimize P wires =>
        obtain ⟨_, _, _, _, z, eq⟩ := ok
        have e : -P.minimum (C.eval x ∘ wires) = ↑z := (P.maximum_dual _).symm.trans eq
        have h : P.minimum (C.eval x ∘ wires) = ↑(-z) := by
          rw [EReal.coe_neg, ← e, neg_neg]
        rw [Gate.eval, h]
        exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
    · simpa [Circuit.eval] using ih prior j

/-- No premise about a replacement LP or about any monotone extension. -/
theorem finite_replacement [Finite ι] (C : Circuit ι (m+1)) (f : (ι → Bool) → Bool)
    (h : C.Separates f) :
    ∃ (n : ℕ) (D : Circuit ι (n+1)), n+1 ≤ 2*(m+1) ∧ D.size ≤ 4*C.size ∧
      (∀ x, checked (3*C.size) x D) ∧ D.Separates f :=
  separation (scoreLemma _) C f h

theorem all_wires [Finite I] (x : I → ι → Bool) (C : Circuit ι m) :
    ∀ᶠ L : ℝ in atTop, ∃ (n : ℕ) (D : Circuit ι n) (ρ : Fin m → Fin n),
      n ≤ 2*m ∧ D.size ≤ 4*C.size ∧ (∀ i, checked (3*C.size) (x i) D) ∧
      (∀ j, j.val + 1 = m → (ρ j).val + 1 = n) ∧
      ∀ i j, D.eval (x i) (ρ j) = enc L (C.eval (x i) j) :=
  compile (scoreLemma I) x C _ le_rfl

/-- In particular, one and the same implementation preserves all strict comparisons,
even between different gates and between different assignments. -/
theorem comparison_table [Finite I] (x : I → ι → Bool) (C : Circuit ι m) :
    ∃ (n : ℕ) (D : Circuit ι n) (ρ : Fin m → Fin n),
      n ≤ 2*m ∧ D.size ≤ 4*C.size ∧ (∀ i, checked (3*C.size) (x i) D) ∧
      (∀ j, j.val + 1 = m → (ρ j).val + 1 = n) ∧
      ∀ i j u v, D.eval (x i) (ρ u) < D.eval (x j) (ρ v) ↔ C.eval (x i) u < C.eval (x j) v := by
  have order : ∀ᶠ L : ℝ in atTop, ∀ i j u v,
      clip L (C.eval (x i) u) < clip L (C.eval (x j) v) ↔ C.eval (x i) u < C.eval (x j) v :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => eventually_clip_lt_iff _ _
  obtain ⟨L, ⟨n, D, ρ, len, size, cert, last, same⟩, compare⟩ := ((all_wires x C).and order).exists
  refine ⟨n, D, ρ, len, size, cert, last, fun i j u v => ?_⟩
  rw [same, same]
  exact EReal.coe_lt_coe_iff.trans (compare i j u v)

#print axioms upper_score
#print axioms fallback
#print axioms scoreLemma
#print axioms checked_finite
#print axioms finite_replacement
#print axioms all_wires
#print axioms comparison_table
end LSLowerBound.Saturate176
end
