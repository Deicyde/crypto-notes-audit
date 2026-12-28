import Std

/- The quantitative step in Note 193's two-sided amalgam construction.
   Counts are unnormalized. No finite bound on the number of generators
   or the number of copies occurs in the constants. -/
namespace Collapse193

variable {A S U : Type}

def total (xs : List A) (f : A → Nat) := (xs.map f).sum

theorem total_le (xs : List A) {f g : A → Nat} (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem total_add (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem total_mul (xs : List A) (d : Nat) (f : A → Nat) :
    total xs (fun x => d * f x) = d * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    rw [ih]

theorem total_const (xs : List A) (d : Nat) : total xs (fun _ => d) = xs.length*d := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap x y xs => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- D = Bool × S, and a copy is one side together with a point of (ℤ/15)^D. -/
abbrev Copy (S : Type) := Bool × ((Bool × S) → Fin 15)

variable [DecidableEq S]

def shift (s : S) (other : Bool) (k : Nat) (c : Copy S) : Copy S :=
  (c.1 ^^ other, fun d => if d = (c.1,s) then c.2 d + Fin.ofNat 15 (k*k) else c.2 d)

def back (s : S) (other : Bool) (k : Nat) (c : Copy S) : Copy S :=
  (c.1 ^^ other, fun d => if d = (c.1 ^^ other,s) then c.2 d - Fin.ofNat 15 (k*k) else c.2 d)

theorem inverse (s : S) (o : Bool) (k : Nat) (c : Copy S) :
    back s o k (shift s o k c) = c ∧ shift s o k (back s o k c) = c := by
  have plus : ∀ a b : Fin 15, a + b - b = a := by decide
  have minus : ∀ a b : Fin 15, a - b + b = a := by decide
  obtain ⟨b,u⟩ := c
  cases b <;> cases o <;> constructor <;> apply Prod.ext
  all_goals first | rfl | (funext d; simp [back, shift]; split <;> simp [plus, minus])

theorem reindex (cs : List (Copy S)) (nd : cs.Nodup) (full : ∀ c, c ∈ cs)
    (s : S) (o : Bool) (k : Nat) (f : Copy S → Nat) :
    total cs (fun c => f (shift s o k c)) = total cs f := by
  have nd' : (cs.map (shift s o k)).Nodup := nd.map _ (fun a b ne h => ne <| by
    have := congrArg (back s o k) h
    simpa only [(inverse s o k a).1, (inverse s o k b).1] using this)
  have perm := (List.perm_ext_iff_of_nodup nd' nd).mpr (fun c =>
    ⟨fun _ => full c, fun _ => List.mem_map.mpr ⟨back s o k c, full _, (inverse s o k c).2⟩⟩)
  simpa only [total, List.map_map, Function.comp_def] using sum_perm (perm.map f)

def labels (s : S) (o : Bool) (ks : List Nat) (z : Copy S → U → U) (c : Copy S) :=
  ks.map (fun k => z (shift s o k c))

def word (fs : List (U → U)) (u : U) := fs.foldr (fun f x => f x) u

/-- Exact cancellation into a target of arbitrary cardinality. -/
theorem kernel_step (s : S) (c : Copy S) (z : Copy S → U → U) (hz : ∀ i, z i = id)
    (g : U → U) (rel : ∀ u,
      g (word (labels s false [1,2,3,4] z c) u) =
        word (labels s true [0,1,2,3,4] z c) u) : g = id := by
  funext u
  simpa [word, labels, hz] using rel u

def paired (τ : U → U) (x : U) := τ x ≠ x ∧ τ (τ x) = x

theorem paired_next (τ : U → U) (inj : Function.Injective τ) (x : U) :
    paired τ (τ x) ↔ paired τ x := by
  unfold paired
  exact and_congr (not_congr inj.eq_iff) inj.eq_iff

/-- At an incoming or outgoing crossing of the two-cycle set, one
    commuting point forces a failing point in the same direction. -/
theorem crossing (τ σ : U → U) (ti : Function.Injective τ) (si : Function.Injective σ)
    (x : U) (cross : ¬ (paired τ x ↔ paired τ (σ x))) (ok : σ (τ x) = τ (σ x)) :
    (paired τ (τ x) ↔ paired τ x) ∧ (paired τ (σ (τ x)) ↔ paired τ (σ x)) ∧
    σ (τ (τ x)) ≠ τ (σ (τ x)) := by
  refine ⟨paired_next τ ti x, by rw [ok, paired_next τ ti], ?_⟩
  intro twice
  apply cross
  have e : σ (τ (τ x)) = τ (τ (σ x)) := twice.trans (congrArg τ ok)
  unfold paired
  rw [← e, ← ok]
  exact and_congr (not_congr si.eq_iff.symm) si.eq_iff.symm

/-- An internal commuting point brings its whole pair with it. -/
theorem whole (τ σ : U → U) (x : U) (here : paired τ x) (there : paired τ (σ x))
    (ok : σ (τ x) = τ (σ x)) : σ (τ (τ x)) = τ (σ (τ x)) := by
  rw [here.2, ok, there.2]

variable [DecidableEq U]

def miss (x y : U) : Nat := if x = y then 0 else 1

theorem word_cost (u : U) (fs : List (U → U)) :
    miss (word fs u) u ≤ total fs (fun f => miss (f u) u) := by
  induction fs with
  | nil => simp [miss, word, total]
  | cons f fs ih =>
    change miss (f (word fs u)) u ≤ miss (f u) u + total fs _
    by_cases h : word fs u = u
    · rw [h]; omega
    · have low : 1 ≤ total fs (fun a => miss (a u) u) := by simpa [miss, h] using ih
      have hi : miss (f (word fs u)) u ≤ 1 := by unfold miss; split <;> omega
      omega

theorem relation_cost (u : U) (g : U → U) (l r : List (U → U)) :
    miss (g u) u ≤ miss (g (word l u)) (word r u) +
      total l (fun f => miss (f u) u) + total r (fun f => miss (f u) u) := by
  have hl := word_cost u l
  have hr := word_cost u r
  by_cases h : word l u = u ∧ word r u = u
  · rw [h.1,h.2]; omega
  · have h' : 1 ≤ miss (word l u) u + miss (word r u) u := by
      unfold miss
      split <;> split <;> simp_all
    have a : miss (g u) u ≤ 1 := by unfold miss; split <;> omega
    omega

theorem shifted_cost (cs : List (Copy S)) (nd : cs.Nodup) (full : ∀ c, c ∈ cs)
    (s : S) (o : Bool) (ks : List Nat) (z : Copy S → U → U) (u : U) :
    total cs (fun c => total (labels s o ks z c) (fun f => miss (f u) u)) =
    ks.length * total cs (fun c => miss (z c u) u) := by
  induction ks with
  | nil =>
    change total cs (fun _ => 0) = 0 * _
    rw [total_const, Nat.mul_zero, Nat.zero_mul]
  | cons k ks ih =>
    change total cs (fun c => miss (z (shift s o k c) u) u +
      total (labels s o ks z c) (fun f => miss (f u) u)) = _
    rw [total_add, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [reindex cs nd full s o k (fun c => miss (z c u) u)]

def side_error (s : S) (z y : Copy S → U → U) (u : U) (c : Copy S) :=
  miss (y c (word (labels s false [1,2,3,4] z c) u)) (word (labels s true [0,1,2,3,4] z c) u)

theorem one_letter (cs : List (Copy S)) (nd : cs.Nodup) (full : ∀ c, c ∈ cs)
    (s : S) (z y : Copy S → U → U) (u : U) :
    total cs (fun c => miss (y c u) u) ≤
      total cs (side_error s z y u) + 9 * total cs (fun c => miss (z c u) u) := by
  have h := total_le cs (fun c => relation_cost u (y c)
    (labels s false [1,2,3,4] z c) (labels s true [0,1,2,3,4] z c))
  rw [total_add, total_add, shifted_cost cs nd full, shifted_cost cs nd full] at h
  simp only [List.length_cons, List.length_nil] at h
  unfold side_error
  omega

/-- Hamming sums over letters, points and copies, including the ζ letter. -/
theorem all_letters (cs : List (Copy S)) (nd : cs.Nodup) (full : ∀ c, c ∈ cs)
    (ss : List S) (us : List U) (z : Copy S → U → U) (y : S → Copy S → U → U) :
    total ss (fun s => total us fun u => total cs (fun c => miss (y s c u) u)) ≤
      total ss (fun s => total us fun u => total cs (side_error s z (y s) u)) +
      ss.length * (9 * total us (fun u => total cs (fun c => miss (z c u) u))) := by
  have h' (s : S) := total_le us (one_letter cs nd full s z (y s))
  simp only [total_add, total_mul] at h'
  have t := total_le ss h'
  rw [total_add, total_const] at t
  exact t

/-- Equal numbers leave and enter the two-cycle set. Each commuting
    crossing has a distinct failing partner in the same direction. -/
theorem correction (outGood outBad inGood inBad insideBad : Nat)
    (balance : outGood + outBad = inGood + inBad)
    (a : outGood ≤ outBad) (b : inGood ≤ inBad) :
    outGood + outBad + insideBad ≤ outBad + inBad + insideBad := by omega

/-- J sheets, g triangles. H and B count failures over all triangles
    and edge incidences. Each failed lift accounts for two points. -/
theorem local_bound (g J A H B M D L : Nat) (dim : 119*(g*J) ≤ 1024*(M+D))
    (open_bad : M ≤ L) (lit_bad : D ≤ L) (path : 2*L ≤ H+B) :
    119 * (g * (A+2*J)) ≤ 119*(g*A) + 2048*(H+B) := by
  rw [Nat.mul_add, Nat.mul_left_comm g 2]
  omega

/-- W is the sum of generator motions, Z the sum of ζ motions, R
    the sum of side errors, and m the number of distinct letters. -/
theorem aggregate (g m W Z R A H B : Nat)
    (h : W ≤ R + m*(9*Z))
    (p : 119*(g*Z) ≤ 119*(g*A) + 2048*(H+B)) :
    119*(g*W) ≤ 119*(g*R) + m*(1071*(g*A) + 18432*(H+B)) := by
  have a := Nat.mul_le_mul_left 119 (Nat.mul_le_mul_left g h)
  have b := Nat.mul_le_mul_left m (Nat.mul_le_mul_left 9 p)
  rw [Nat.mul_add g R, Nat.mul_left_comm g m, Nat.mul_left_comm g 9,
    Nat.mul_add, Nat.mul_left_comm 119 m, Nat.mul_left_comm 119 9] at a
  apply Nat.le_trans a
  apply Nat.add_le_add_left
  simpa only [Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul] using b

/-- A uniform defect bound controls every generator separately. -/
theorem maximum_cost (s z d : Nat) (localCost : 119*z ≤ 119*d + 2048*(d + 3*d))
    (side : s ≤ d + 9*z) : 119*s ≤ 74918*d := by omega

/-- Family weights in order: side, involution, commutation and triangle. -/
theorem factor : 119 + 1071 + 55296 + 18432 = 74918 ∧ 74918 < 630 * 119 := by decide

#print axioms inverse
#print axioms reindex
#print axioms kernel_step
#print axioms paired_next
#print axioms crossing
#print axioms whole
#print axioms word_cost
#print axioms relation_cost
#print axioms shifted_cost
#print axioms one_letter
#print axioms all_letters
#print axioms correction
#print axioms local_bound
#print axioms aggregate
#print axioms maximum_cost
#print axioms factor

end Collapse193
