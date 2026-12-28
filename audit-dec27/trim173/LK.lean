import Maps

/-! Reuse the structural renaming verifications in finding-34/Note173Names.lean.
Here the source and target presentations and their variables can differ.
No injectivity of the proof substitution or of either component of a Hom
is required. All list occurrences, including repeated gates, are retained. -/
namespace Trim173.Sequents
open ProofSystems DepthHierarchy DepthHierarchy.LK

variable (f : Nat → Nat)
def litMap (l : Literal Nat) : Literal Nat := (f l.1, l.2)
def changeNames : Formula Nat → Formula Nat
  | .lit l => .lit (litMap f l)
  | .or xs => .or (xs.map changeNames)
  | .and xs => .and (xs.map changeNames)

def row (Γ : Line Nat) : Line Nat := Γ.map (changeNames f)

theorem neg (x : Formula Nat) :
    changeNames f x.neg = (changeNames f x).neg := by
  cases x with
  | lit l => simp only [Formula.neg, changeNames, negate, litMap]
  | or xs | and xs =>
    simp only [Formula.neg, changeNames, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact neg a
termination_by sizeOf x
decreasing_by all_goals have := List.sizeOf_lt_of_mem ha; simp; omega

theorem cost (x : Formula Nat) :
    (changeNames f x).size = x.size := by
  cases x with
  | lit l => simp only [Formula.size, changeNames]
  | or xs | and xs =>
    simp only [changeNames, Formula.size, List.map_map]
    apply congrArg (fun l : List Nat => l.sum + 1)
    apply List.map_congr_left
    intro a ha
    exact cost a
termination_by sizeOf x
decreasing_by all_goals have := List.sizeOf_lt_of_mem ha; simp; omega

theorem same_size (L : List (Line Nat)) : LK.size (L.map (row f)) = LK.size L := by
  unfold LK.size
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro Γ _
  simp only [Function.comp_apply, Line.size, row, List.map_map]
  apply congrArg (fun l : List Nat => l.sum + 1)
  exact List.map_congr_left fun a _ => cost f a

theorem depth {x : Formula Nat} {d : Nat} (h : Depth d x) : Depth d (changeNames f x) := by
  induction h with
  | lit => rw [changeNames]; exact .lit _
  | or _ ih => rw [changeNames]; apply Depth.or; intro y hy; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy; exact ih z hz
  | and _ ih => rw [changeNames]; apply Depth.and; intro y hy; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy; exact ih z hz

theorem fan {x : Formula Nat} {d k : Nat} (h : DepthFanIn d k x) :
    DepthFanIn d k (changeNames f x) := by
  induction h with
  | lit => rw [changeNames]; exact .lit _
  | @bottomOr d k ls h =>
    simpa only [changeNames, List.map_map, Function.comp_def] using
      (DepthFanIn.bottomOr (d := d) (k := k) (ls := ls.map (litMap f)) (by simpa using h))
  | @bottomAnd d k ls h =>
    simpa only [changeNames, List.map_map, Function.comp_def] using
      (DepthFanIn.bottomAnd (d := d) (k := k) (ls := ls.map (litMap f)) (by simpa using h))
  | or _ ih => rw [changeNames]; apply DepthFanIn.or; intro y hy; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy; exact ih z hz
  | and _ ih => rw [changeNames]; apply DepthFanIn.and; intro y hy; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy; exact ih z hz

variable {F G : CNF Nat}
theorem step (h : ∀ C ∈ F, C.map (litMap f) ∈ G) {ps : List (Line Nat)} {l : Line Nat}
    (a : Infers F ps l) : Infers G (ps.map (row f)) (row f l) := by
  cases a with
  | clause hc =>
    simpa only [row, List.map_map, List.map_nil, Function.comp_def, changeNames] using
      Infers.clause (h _ hc)
  | excludedMiddle y => simp only [List.map_cons, List.map_nil, row, changeNames, litMap]; exact .excludedMiddle (f y)
  | weaken hw => exact .weaken (List.map_subset _ hw)
  | cut =>
    simp only [row, List.map_cons, List.map_nil, neg]
    exact .cut _ _
  | or _ ht => simp only [List.map_cons, List.map_nil, row, changeNames]; exact .or _ (List.mem_map_of_mem ht)
  | and =>
    simp only [row, List.map_map, List.map_cons, changeNames, Function.comp_def]
    simpa only [List.map_map, Function.comp_def] using
      (Infers.and (τ := G) (List.map (changeNames f) _) (List.map (changeNames f) _))

theorem derivation (h : ∀ C ∈ F, C.map (litMap f) ∈ G) {L : List (Line Nat)}
    (a : Derivation (Infers F) L) : Derivation (Infers G) (L.map (row f)) := by
  induction a with
  | nil => exact .nil
  | cons _ s sub ih => exact .cons ih (step f h s) (List.map_subset _ sub)

def Attain (P : Formula Nat → Prop) (F : CNF Nat) (s : Nat) : Prop :=
  ∃ L, Refutation P F L ∧ LK.size L = s

variable {A B : ThreeCNF} {a : A.Var → Nat} {b : B.Var → Nat}

/-- Extend a map on names arbitrarily away from the image of the source.
A hypothesis is needed only for names which the input itself uses. -/
theorem substitution (h : Hom A B) (ha : A.Renamed a F) (hb : B.Renamed b G) :
    ∃ g : Nat → Nat, (∀ v, g (a v) = b (h.var v)) ∧ ∀ C ∈ F, C.map (litMap g) ∈ G := by
  classical
  let g : Nat → Nat := fun n => if e : ∃ v, a v = n then b (h.var e.choose) else 0
  have agree (v : A.Var) : g (a v) = b (h.var v) := by
    have hv : ∃ w, a w = a v := ⟨v, rfl⟩
    unfold g
    rw [dite_eq_left hv, ha.injective hv.choose_spec]
  refine ⟨g, agree, ?_⟩
  intro C hc
  obtain ⟨i, rfl⟩ := (ha.mem_iff C).mp hc
  apply (hb.mem_iff _).mpr
  refine ⟨h.clause i, ?_⟩
  simp only [ThreeCNF.clause, h.lit, List.map_cons, List.map_nil, litMap, agree]

theorem transport (h : Hom A B) (ha : A.Renamed a F) (hb : B.Renamed b G)
    (P : Formula Nat → Prop) (keep : ∀ (g : Nat → Nat) {x}, P x → P (changeNames g x))
    (s : Nat) : Attain P F s → Attain P G s := by
  obtain ⟨g, _, clauses⟩ := substitution h ha hb
  rintro ⟨L, proof, rfl⟩
  refine ⟨L.map (row g), ⟨derivation g clauses proof.derivation, ?_, ?_⟩, same_size g L⟩
  · exact List.mem_map.mpr ⟨[], proof.empty, rfl⟩
  · intro Γ hΓ φ hφ
    obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.mp hΓ
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
    exact keep g (proof.allowed Δ hΔ ψ hψ)

/-- Identical sets of attainable symbol counts, for both native depth predicates. -/
theorem attainable_sizes (h : Both A B) (ha : A.Renamed a F) (hb : B.Renamed b G)
    (d k s : Nat) :
    (Attain (Depth d) F s ↔ Attain (Depth d) G s) ∧
    (Attain (DepthFanIn d k) F s ↔ Attain (DepthFanIn d k) G s) := by
  obtain ⟨⟨m⟩, ⟨n⟩⟩ := h
  exact ⟨⟨transport m ha hb _ (fun g => depth g) s, transport n hb ha _ (fun g => depth g) s⟩,
         ⟨transport m ha hb _ (fun g => fan g) s, transport n hb ha _ (fun g => fan g) s⟩⟩

/-- Under the target's input-size bound, the witness required for a given
depth and budget in Theorem 1.1 retains both exponents unchanged. -/
theorem depth_separation (h : Both A B) (ha : A.Renamed a F) (hb : B.Renamed b G)
    (d N c : Nat) (δ : ℝ) (bound : G.size ≤ N)
    (easy : ∃ L, Refutation (Depth d) F L ∧ LK.size L ≤ N ^ c)
    (hard : ∀ L, Refutation (Depth (d - 1)) F L →
      (2 : ℝ) ^ (N : ℝ) ^ (δ / d) ≤ LK.size L) :
    G.WidthAtMost 3 ∧ G.size ≤ N ∧
    (∃ L, Refutation (Depth d) G L ∧ LK.size L ≤ N ^ c) ∧
    (∀ L, Refutation (Depth (d - 1)) G L →
      (2 : ℝ) ^ (N : ℝ) ^ (δ / d) ≤ LK.size L) := by
  refine ⟨?_, bound, ?_, ?_⟩
  · intro C hc
    obtain ⟨i, rfl⟩ := (hb.mem_iff C).mp hc
    simp [ThreeCNF.clause]
  · obtain ⟨L, ref, le⟩ := easy
    obtain ⟨L', ref', eq⟩ := (attainable_sizes h ha hb d 0 (LK.size L)).1.mp ⟨L, ref, rfl⟩
    exact ⟨L', ref', eq.le.trans le⟩
  · intro L ref
    obtain ⟨L', ref', eq⟩ := (attainable_sizes h ha hb (d - 1) 0 (LK.size L)).1.mpr ⟨L, ref, rfl⟩
    rw [← eq]
    exact hard L' ref'

/-- Transfer the proof-size clauses of Theorem 1.2 simultaneously. The upper
bound is expressed in terms of the target's own size. This arithmetic step
uses two bounds on the inputs. It makes no assertion about uniformity. -/
theorem fan_in_separation (h : Both A B) (ha : A.Renamed a F) (hb : B.Renamed b G)
    (d k n c : Nat)
    (small : F.size ≤ n ^ (c * (d + 1))) (large : n ^ (d + 1) ≤ G.size)
    (easy : ∃ L, Refutation (DepthFanIn d (k + 1)) F L ∧ LK.size L ≤ F.size ^ c)
    (hard : ∀ L, Refutation (DepthFanIn d k) F L → 2 ^ n ≤ LK.size L) :
    (∃ L, Refutation (DepthFanIn d (k + 1)) G L ∧ LK.size L ≤ G.size ^ (c * c)) ∧
    (∀ L, Refutation (DepthFanIn d k) G L → 2 ^ n ≤ LK.size L) := by
  constructor
  · obtain ⟨L, ref, le⟩ := easy
    obtain ⟨L', ref', eq⟩ := (attainable_sizes h ha hb d (k + 1) (LK.size L)).2.mp ⟨L, ref, rfl⟩
    refine ⟨L', ref', ?_⟩
    rw [eq, Nat.pow_mul]
    apply Nat.le_trans le
    apply Nat.pow_le_pow_left
    apply Nat.le_trans small
    rw [Nat.mul_comm c, Nat.pow_mul]
    exact Nat.pow_le_pow_left large _
  · intro L ref
    obtain ⟨L', ref', eq⟩ := (attainable_sizes h ha hb d k (LK.size L)).2.mpr ⟨L, ref, rfl⟩
    exact eq ▸ hard L' ref'

#print axioms same_size
#print axioms depth
#print axioms fan
#print axioms derivation
#print axioms substitution
#print axioms transport
#print axioms attainable_sizes
#print axioms depth_separation
#print axioms fan_in_separation
end Trim173.Sequents
