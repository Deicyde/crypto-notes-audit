import Partition
import Std

/-! Note 143. Images of the products partition the inputs even when neither
party knows the opposite coordinates. We never assume Rectangles.known. -/
namespace FullCut143
open Rectangles

variable {I B : Type} {v : Views I B} {p q r : Shares I} {x y : Bits I}

def image (v : Views I B) (p : Shares I) (x : Bits I) : Prop :=
  ∃ q, inside v p q ∧ total q = x

def period (v : Views I B) (p : Shares I) (c : Bits I) : Prop :=
  ∀ u, inside v p (move c u) ↔ inside v p u

def zero (I : Type) : Bits I := fun _ => false

theorem compose (a b : Bits I) (q : Shares I) :
    move (plus a b) q = move a (move b q) := by
  apply Prod.ext <;> funext i <;> simp only [move,plus] <;>
    cases a i <;> cases b i <;> cases q.1 i <;> cases q.2 i <;> rfl

theorem identity (q : Shares I) : move (zero I) q = q := by
  apply Prod.ext <;> funext i <;> simp [move,plus,zero]

theorem periods (v : Views I B) (p : Shares I) :
    period v p (zero I) ∧
    ∀ a b, period v p a → period v p b → period v p (plus a b) := by
  refine ⟨fun q => by rw [identity], ?_⟩
  intro a b ha hb u
  rw [compose, ha, hb]

theorem total_move (c : Bits I) (q : Shares I) : total (move c q) = total q :=
  cancel _ _ _

theorem free (q : Shares I) {c d : Bits I} (e : move c q = move d q) : c = d := by
  funext i
  have eq := congrFun (congrArg Prod.fst e) i
  simp only [move,plus] at eq
  cases a : q.1 i <;> cases b : c i <;> cases f : d i <;> simp_all

theorem align (e : total q = total r) : move (plus q.1 r.1) q = r := by
  apply Prod.ext
  · funext i
    simp only [move,plus]
    cases q.1 i <;> cases r.1 i <;> rfl
  · funext i
    have b := congrFun e i
    simp only [total,move,plus] at b ⊢
    cases a : q.1 i <;> cases c : q.2 i <;> cases d : r.1 i <;> cases f : r.2 i <;> simp_all

theorem image_move (c : Bits I) (p : Shares I) (v : Views I B) (x : Bits I) :
    image v (move c p) x ↔ image v p x := by
  constructor
  · rintro ⟨q,h,rfl⟩
    refine ⟨move c q, ?_,total_move _ _⟩
    have e : move c (move c q) = q := by
      rw [← compose, show plus c c = zero I by funext i; simp [plus,zero], identity]
    apply (translates c).mp
    rwa [e]
  · rintro ⟨q,h,rfl⟩
    exact ⟨move c q,(translates c).mpr h,total_move _ _⟩

/-- Distinct images of products are disjoint. All inputs occur. -/
theorem partition (h : square v) :
    (∀ x, ∃ p, image v p x) ∧
      ∀ p q x, image v p x → image v q x → ∀ y, image v p y ↔ image v q y := by
  refine ⟨fun x => ⟨(x,zero I),(x,zero I),⟨rfl,rfl⟩,by funext i; simp [total, plus, zero]⟩, ?_⟩
  rintro p q x ⟨a,ha,ea⟩ ⟨b,hb,eb⟩ y
  let c := plus a.1 b.1
  have same : move c a = b := align (ea.trans eb.symm)
  have hit : inside v (move c p) b := same ▸ (translates c).mpr ha
  rw [← image_move c p v y]
  exact exists_congr fun z => and_congr_left' (coincide h hit hb z)

theorem period_iff (h : square v) (hq : inside v p q) (c : Bits I) :
    period v p c ↔ inside v p (move c q) := by
  refine ⟨fun hp => (hp q).mpr hq, fun hit z => ?_⟩
  exact (coincide h hit ((translates c).mpr hq) (move c z)).trans (translates c)

/-- A fiber is in bijection with the same space of periods at every sum. -/
theorem fiber (h : square v) (hq : inside v p q) :
    (∀ c, period v p c → inside v p (move c q) ∧ total (move c q) = total q) ∧
    (∀ r, inside v p r → total r = total q →
      ∃ c, period v p c ∧ move c q = r ∧ ∀ d, move d q = r → d = c) := by
  refine ⟨fun c hc => ⟨(hc q).mpr hq,total_move _ _⟩, ?_⟩
  intro r hr e
  have eq := align e.symm
  exact ⟨_,(period_iff h hq _).mpr (by rw [eq]; exact hr),eq,
    fun _ hd => free q (hd.trans eq.symm)⟩

/-- One transversal per common-period coset, plus a complementary
subspace for each side. The side tests can be defined on the whole cube. -/
structure Sections (v : Views I B) (p : Shares I) (L R U V : Bits I → Prop) : Prop where
  disjoint : ∀ c, U c → V c → c = zero I
  reachL : ∀ x, ∃ b, period v p b ∧ V b ∧ L (plus x b)
  reachR : ∀ y, ∃ a, period v p a ∧ U a ∧ R (plus y a)
  stableL : ∀ x a, L x → U a → L (plus x a)
  stableR : ∀ y b, R y → V b → R (plus y b)
  diffL : ∀ x c, L x → L (plus x c) → period v p c → U c
  diffR : ∀ y c, R y → R (plus y c) → period v p c → V c

def retained (v : Views I B) (p : Shares I) (L R : Bits I → Prop) (q : Shares I) : Prop :=
  inside v p q ∧ L q.1 ∧ R q.2

variable {L R U V : Bits I → Prop}

theorem covers (s : Sections v p L R U V) :
    image v p x ↔ ∃ q, retained v p L R q ∧ total q = x := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨b,hb,vb,lb⟩ := s.reachL q.1
    obtain ⟨a,ha,ua,ra⟩ := s.reachR q.2
    have e : plus a b = plus b a := by funext i; simp [plus,Bool.xor_comm]
    refine ⟨move (plus a b) q, ⟨((periods v p).2 a b ha hb q).mpr hq, ?_, ?_⟩, total_move _ _⟩
    · rw [compose]
      exact s.stableL _ _ lb ua
    · rw [e, compose]
      exact s.stableR _ _ ra vb
  · rintro ⟨q,hq,eq⟩
    exact ⟨q,hq.1,eq⟩

theorem unique (h : square v) (s : Sections v p L R U V)
    (hq : retained v p L R q) (hr : retained v p L R r) (e : total q = total r) : q = r := by
  let c := plus q.1 r.1
  have eq : move c q = r := align e
  rw [← eq] at hr
  have hc := (period_iff h hq.1 c).mpr hr.1
  have zero_c : c = zero I :=
    s.disjoint c (s.diffL _ _ hq.2.1 hr.2.1 hc) (s.diffR _ _ hq.2.2 hr.2.2 hc)
  rwa [zero_c, identity] at eq

#print axioms periods
#print axioms free
#print axioms align
#print axioms image_move
#print axioms partition
#print axioms period_iff
#print axioms fiber
#print axioms covers
#print axioms unique
end FullCut143

namespace FullCut143

/-- For each side, m is the number of common-period cosets in it.
The original size is m * 2^t. Keep either half of a basis of the t-dimensional
period space. If the original size is at least 2^(2r), the new one is at least 2^r. -/
theorem enough (m t r u : Nat) (positive : 1 ≤ m) (half : t / 2 ≤ u)
    (large : 2 ^ (2*r) ≤ m * 2 ^ t) : 2 ^ r ≤ m * 2 ^ u := by
  by_cases h : r ≤ u
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h) (Nat.le_mul_of_pos_left _ positive)
  have small : t ≤ u + r := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^r from Nat.pow_pos (by decide))
  rw [← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add, ← Nat.two_mul]
  exact Nat.le_trans large (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small))

/-- Counts at the read-once list cutoff. E = n / 10^9 and r = ceil E.
The base-2 logarithm of the density penalty is at most 2r.
Use ln 2 ≤ 3/4. The last inequality bounds the small-parts exponent
using three switched-off lists, each costing n / 10^7 bits. -/
theorem margins (n r s : Nat) (ceiling : n ≤ 10^9*r ∧ 10^9*r < n + 10^9)
    (root : 10^9*(s+4) ≤ n) :
    2 ≤ r ∧ 2*r-1 ≤ 3*(r-1) ∧
    3 * (2*r) * 10^9 ≤ 8*n ∧
    3*(100*n) + (1 + 2*r + s + 2)*10^9 ≤ 1000*n := by omega

/-- The finite estimate exp(1) ≥ 1 + 1 + 1/2 + 1/6 suffices for ln 2 < 3/4. -/
theorem log_constant : 2^4 * 3^3 < (8:Nat)^3 := by decide

#print axioms enough
#print axioms margins
#print axioms log_constant
end FullCut143

namespace FullCut143
open Rectangles
variable {I : Type} [DecidableEq (Bits I)]

def plant (g : Bits I → Bool) (H : List (Bits I)) (x : Bits I) : Bool :=
  if x ∈ H then false else g x

/-- With unique representations, changing the extractor on H
can remove at most |H| ones from the list of sums. -/
theorem losses (g : Bits I → Bool) (H xs : List (Bits I)) (nd : xs.Nodup) :
    xs.countP (plant g H) ≤ xs.countP g ∧
    xs.countP g ≤ xs.countP (plant g H) + H.length := by
  let hit := fun x => decide (x ∈ H)
  have size : xs.countP hit ≤ H.length := by
    rw [List.countP_eq_length_filter]
    apply (List.filter_sublist.nodup nd).length_le_of_subset
    intro x h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have change : xs.countP (plant g H) ≤ xs.countP g ∧
      xs.countP g ≤ xs.countP (plant g H) + xs.countP hit := by
    clear size nd
    induction xs with
    | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | cons x xs ih =>
      by_cases hx : x ∈ H <;> cases eq : g x <;>
        simp [plant, hit, hx, eq] at * <;> omega
  omega

/-- Each side has at least K elements and the planted subspace has size
at most 2K. The old bias 1/n grows to at most 2/n after planting. -/
theorem planted_bound (K n m H before after : Nat)
    (side : 2*n ≤ K) (many : K*K ≤ m) (little : H ≤ 2*K)
    (old : n*m ≤ 2*n*before + 2*m ∧ 2*n*before ≤ n*m + 2*m)
    (loss : after ≤ before ∧ before ≤ after + H) :
    n*m ≤ 2*n*after + 4*m ∧ 2*n*after ≤ n*m + 4*m := by
  have f : n*H ≤ m := calc
    _ ≤ n*(2*K) := Nat.mul_le_mul_left n little
    _ = (2*n)*K := by grind
    _ ≤ K*K := Nat.mul_le_mul_right K side
    _ ≤ m := many
  have p := Nat.mul_le_mul_left n loss.1
  have q := Nat.mul_le_mul_left n loss.2
  rw [Nat.mul_add] at q
  simp only [Nat.mul_assoc] at old ⊢
  omega

theorem subgroup_failure (g : Bits I → Bool) (H : List (Bits I))
    (closed : ∀ x ∈ H, ∀ y ∈ H, plus x y ∈ H) :
    ∀ x ∈ H, ∀ y ∈ H, plant g H (plus x y) = false := by
  intro x hx y hy
  simp [plant, closed x hx y hy]

#print axioms losses
#print axioms planted_bound
#print axioms subgroup_failure
end FullCut143
