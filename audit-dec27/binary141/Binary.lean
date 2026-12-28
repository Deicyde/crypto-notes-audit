import Std

/- The old variables have type V, the equation occurrences have type E.
   A layout solves its third position from the two stored positions. -/
namespace Binary141

inductive Port where
  | l | r | out
  deriving DecidableEq

structure Layout (V E D : Type) where
  name : E → Port → V
  recover : E → D → D → D

variable {V E D R : Type}

def Layout.read (P : Layout V E D) (e : E) (u : D × D) : Port → D
  | .l => u.1
  | .r => u.2
  | .out => P.recover e u.1 u.2

def Layout.pack (P : Layout V E D) (x : V → D) (e : E) : D × D :=
  (x (P.name e .l), x (P.name e .r))

def Layout.holds (P : Layout V E D) (x : V → D) (e : E) : Prop :=
  P.recover e (x (P.name e .l)) (x (P.name e .r)) = x (P.name e .out)

def Layout.legal (P : Layout V E D) (atE : E → Prop) (y : E → D × D) : Prop :=
  ∀ e f, atE e → atE f → ∀ i j, P.name e i = P.name f j →
    P.read e (y e) i = P.read f (y f) j

variable (P : Layout V E D)

theorem read_pack {x : V → D} {e : E} (h : P.holds x e) (i : Port) :
    P.read e (P.pack x e) i = x (P.name e i) := by
  cases i with
  | l | r => rfl
  | out => exact h

theorem encode {x : V → D} {A : E → Prop} (h : ∀ e, A e → P.holds x e) :
    P.legal A (P.pack x) := by
  intro e f he hf i j same
  rw [read_pack P (h e he), read_pack P (h f hf), same]

/-- Gluing also includes constraints between different ports of the same equation. -/
theorem decode (fallback : D) {y : E → D × D} (h : P.legal (fun _ => True) y) :
    ∃ x : V → D, (∀ e, P.holds x e) ∧ P.pack x = y := by
  classical
  let occurs (v : V) := ∃ t : E × Port, P.name t.1 t.2 = v
  let value (t : E × Port) := P.read t.1 (y t.1) t.2
  let x (v : V) := if hv : occurs v then value (Classical.choose hv) else fallback
  have reads (e : E) (i : Port) : x (P.name e i) = P.read e (y e) i := by
    have hv : occurs (P.name e i) := ⟨(e,i), rfl⟩
    unfold x
    rw [dite_eq_left hv]
    exact h _ _ trivial trivial _ _ (Classical.choose_spec hv)
  refine ⟨x, fun e => ?_, funext fun e => ?_⟩
  · unfold Layout.holds
    rw [reads, reads, reads]
    rfl
  · unfold Layout.pack
    rw [reads, reads]
    rfl

def pairOp (m : D → D → D → D) (a b c : D × D) : D × D :=
  (m a.1 b.1 c.1, m a.2 b.2 c.2)

theorem portOp (m : D → D → D → D)
    (affine : ∀ (e : E) a b c x y z, P.recover e (m a b c) (m x y z) =
      m (P.recover e a x) (P.recover e b y) (P.recover e c z))
    (e : E) (a b c : D × D) (i : Port) :
    P.read e (pairOp m a b c) i =
      m (P.read e a i) (P.read e b i) (P.read e c i) := by
  cases i with
  | l | r => rfl
  | out => exact affine _ _ _ _ _ _ _

theorem preserve (m : D → D → D → D)
    (affine : ∀ (e : E) a b c x y z, P.recover e (m a b c) (m x y z) =
      m (P.recover e a x) (P.recover e b y) (P.recover e c z))
    (e f : E) (i j : Port) (a b c u v w : D × D)
    (ha : P.read e a i = P.read f u j) (hb : P.read e b i = P.read f v j)
    (hc : P.read e c i = P.read f w j) :
    P.read e (pairOp m a b c) i = P.read f (pairOp m u v w) j := by
  rw [portOp P m affine, portOp P m affine, ha, hb, hc]

theorem affineInt (A B C a b c x y z : Int) :
    A * (a-b+c) + B * (x-y+z) + C =
      (A*a+B*x+C) - (A*b+B*y+C) + (A*c+B*z+C) := by
  simp only [Int.mul_add, Int.mul_sub]
  omega

theorem taylor (m : D → D → D → D) (l : ∀ a b, m a a b = b)
    (r : ∀ a b, m a b b = a) (x y : D × D) :
    pairOp m x x y = pairOp m y y y ∧ pairOp m y x x = pairOp m y y y := by
  have left : ∀ a b, pairOp m a a b = b := by intro a b; simp [pairOp, l]
  have right : ∀ a b, pairOp m a b b = a := by intro a b; simp [pairOp, r]
  rw [left, right y x, left y y]
  exact ⟨rfl, rfl⟩

/- Scope lists permit repetitions. Their lengths bound the sizes of the
   underlying sets. Row permutations are written with both inverse maps. -/
def Same (T : List V) (x y : V → D) : Prop := ∀ v ∈ T, x v = y v

structure Reindex (R : Type) where
  to : R → R
  back : R → R
  left : ∀ i, back (to i) = i
  right : ∀ i, to (back i) = i

structure Tables (m : Nat) (V D R : Type) where
  row : List V → R → V → D
  fit : ∀ W U, W ⊆ U → U.length ≤ m → ∃ p : Reindex R, ∀ i, Same W (row U (p.to i)) (row W i)

def stored (T : List E) : List V := T.flatMap fun e => [P.name e .l, P.name e .r]
def full (T : List E) : List V := T.flatMap fun e => [P.name e .l, P.name e .r, P.name e .out]

theorem lengths (T : List E) :
    (stored P T).length = 2*T.length ∧ (full P T).length = 3*T.length := by
  induction T with
  | nil => simp [stored, full]
  | cons e T ih =>
    unfold stored full at *
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *
    omega

theorem subset {W U : List E} (sub : W ⊆ U) : stored P W ⊆ stored P U := by
  intro v hv
  obtain ⟨e, he, mem⟩ := List.mem_flatMap.mp hv
  exact List.mem_flatMap.mpr ⟨e, sub he, mem⟩

theorem storedFull (T : List E) : stored P T ⊆ full P T := by
  intro v hv
  obtain ⟨e, he, mem⟩ := List.mem_flatMap.mp hv
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  simp at mem ⊢
  exact mem.imp_right Or.inl

theorem same_iff (T : List E) (x y : V → D) :
    Same T (P.pack x) (P.pack y) ↔ Same (stored P T) x y := by
  constructor
  · intro eq v hv
    obtain ⟨e, he, mem⟩ := List.mem_flatMap.mp hv
    simp at mem
    rcases mem with rfl | rfl
    · exact congrArg Prod.fst (eq e he)
    · exact congrArg Prod.snd (eq e he)
  · intro eq e he
    apply Prod.ext
    · exact eq _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
    · exact eq _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩)

variable {k : Nat} (L : Tables (4*k) V D R)

def push : Tables (2*k) E (D × D) R where
  row T i := P.pack (L.row (stored P T) i)
  fit W U sub size := by
    have bound : (stored P U).length ≤ 4*k := by rw [(lengths P U).1]; omega
    obtain ⟨p, fit⟩ := L.fit _ _ (subset P sub) bound
    exact ⟨p, fun i => (same_iff P W _ _).2 (fit i)⟩

/-- Legality is required at level k. No legality for larger new scopes is needed. -/
theorem legal
    (valid : ∀ S, S.length ≤ 4*k → ∀ i e, (∀ j, P.name e j ∈ S) → P.holds (L.row S i) e)
    (T : List E) (size : T.length ≤ k) (i : R) :
    P.legal (fun e => e ∈ T) ((push P L).row T i) := by
  have bound : (full P T).length ≤ 4*k := by rw [(lengths P T).2]; omega
  obtain ⟨p, fit⟩ := L.fit _ _ (storedFull P T) bound
  have agree := (same_iff P T _ _).2 (fit i)
  have ok : P.legal (fun e => e ∈ T) (P.pack (L.row (full P T) (p.to i))) := by
    apply encode
    intro e he
    apply valid _ bound
    intro j
    exact List.mem_flatMap.mpr ⟨e, he, by cases j <;> simp⟩
  intro e f he hf a b named
  change P.read e (P.pack _ e) a = P.read f (P.pack _ f) b
  rw [← agree e he, ← agree f hf]
  exact ok e f he hf a b named

noncomputable def count {m : Nat} (A : Tables m V D R) (rows : List R) (S : List V) (i : R) : Nat := by
  classical
  exact (rows.filter fun j => decide (Same S (A.row S j) (A.row S i))).length

theorem count_eq (rows : List R) (T : List E) (i : R) :
    count (push P L) rows T i = count L rows (stored P T) i := by
  classical
  unfold count
  have compare (j : R) :
      Same T ((push P L).row T j) ((push P L).row T i) ↔
      Same (stored P T) (L.row (stored P T) j) (L.row (stored P T) i) := same_iff P T _ _
  simp only [compare]

theorem inherits (rows : List R) (N : Nat)
    (divides : ∀ S, S.length ≤ 4*k → ∀ i, count L rows S i ∣ N)
    (T : List E) (size : T.length ≤ 2*k) (i : R) :
    count (push P L) rows T i ∣ N := by
  rw [count_eq]
  exact divides _ (by rw [(lengths P T).1]; omega) _

#print axioms read_pack
#print axioms encode
#print axioms decode
#print axioms portOp
#print axioms preserve
#print axioms affineInt
#print axioms taylor
#print axioms lengths
#print axioms subset
#print axioms storedFull
#print axioms same_iff
#print axioms push
#print axioms legal
#print axioms count_eq
#print axioms inherits
end Binary141
