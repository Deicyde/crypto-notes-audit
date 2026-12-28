import Std

/-! Definitions and basic substitution identities under the upstream CC0
option. Source ranges in pump.py. Only the numeral notation is local. -/

local notation "ℕ" => Nat
namespace WordEquations

variable {α ι : Type}

/-! ## Word equations -/

/-- A string of letters and variables. -/
abbrev Pattern (α : Type) := List (α ⊕ ℕ)

/-- The letter `a`, as a symbol of such a string. -/
@[match_pattern] abbrev letter (a : α) : α ⊕ ℕ := .inl a

/-- The variable Xₙ. -/
@[match_pattern] abbrev var (n : ℕ) : α ⊕ ℕ := .inr n

/-- The word that a string of letters and variables becomes under the substitution `σ`. -/
def substitute (σ : ℕ → List α) (E : Pattern α) : List α :=
  E.flatMap fun
    | letter a => [a]
    | var n => σ n

/-- The indices of the variables in a string, listed once for each occurrence. -/
def occurrences (E : Pattern α) : List ℕ := E.filterMap Sum.getRight?

/-- An equation between two strings of letters and variables. -/
structure WordEquation (α : Type) where
  left : Pattern α
  right : Pattern α

/-- The substitution `σ` makes the two sides equal. -/
def WordEquation.IsSolution (E : WordEquation α) (σ : ℕ → List α) : Prop :=
  substitute σ E.left = substitute σ E.right

/-- Each variable occurs at most once on each side. -/
def WordEquation.IsRegular (E : WordEquation α) : Prop :=
  (occurrences E.left).Nodup ∧ (occurrences E.right).Nodup

/-- The two sides have the same variables, and each of them occurs exactly once on each side. -/
def WordEquation.IsStrictlyRegular (E : WordEquation α) : Prop :=
  (occurrences E.left).Nodup ∧ (occurrences E.left).Perm (occurrences E.right)

/-- The indices of the variables that occur in the equation. -/
def WordEquation.variables (E : WordEquation α) : List ℕ :=
  occurrences E.left ++ occurrences E.right
/-- The other usual form of the problem: a system of word equations in which the pair `(i, j)` stands for the
constraint |Xᵢ| = |Xⱼ|. -/
structure EqualLengthSystem (α : Type) where
  equations : List (WordEquation α)
  equalLengths : List (ℕ × ℕ)

/-- The substitution `σ` solves all the equations and satisfies the constraints. -/
def EqualLengthSystem.IsSolution (I : EqualLengthSystem α) (σ : ℕ → List α) : Prop :=
  (∀ E ∈ I.equations, E.IsSolution σ) ∧ ∀ p ∈ I.equalLengths, (σ p.1).length = (σ p.2).length

variable {α : Type} {σ τ : ℕ → List α} {ρ : ℕ → ℕ} {E F : Pattern α}

/-! ## Strings of letters and variables -/

@[simp] theorem substitute_nil : substitute σ [] = [] := rfl
@[simp] theorem substitute_letter (a : α) : substitute σ (letter a :: E) = a :: substitute σ E := rfl
@[simp] theorem substitute_var (n : ℕ) : substitute σ (var n :: E) = σ n ++ substitute σ E := rfl
@[simp] theorem substitute_append : substitute σ (E ++ F) = substitute σ E ++ substitute σ F := List.flatMap_append

@[simp] theorem occurrences_nil : occurrences ([] : Pattern α) = [] := rfl
@[simp] theorem occurrences_letter (a : α) : occurrences (letter a :: E) = occurrences E := rfl
@[simp] theorem occurrences_var (n : ℕ) : occurrences (var n :: E) = n :: occurrences E := rfl
@[simp] theorem occurrences_append : occurrences (E ++ F) = occurrences E ++ occurrences F := List.filterMap_append

@[simp] theorem occurrences_map_var (l : List ℕ) : occurrences (l.map (var (α := α))) = l := by
  induction l <;> simp [*]

/-- Only the variables that occur matter. -/
theorem substitute_congr (h : ∀ n ∈ occurrences E, σ n = τ n) : substitute σ E = substitute τ E := by
  induction E with
  | nil => rfl
  | cons s E ih => cases s <;> simp_all

namespace Fan

def copies (v : List α) (k : ℕ) := (List.replicate k v).flatten

theorem copies_length (v : List α) (k : ℕ) :
    (copies v k).length = k * v.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    have e : copies v (k+1) = v ++ copies v k := by simp [copies, List.replicate_succ]
    rw [e, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- The length difference, except that zero is replaced by one. -/
def period (p r : ℕ) : ℕ := max 1 ((p-r) + (r-p))

theorem period_pos (p r : ℕ) : 0 < period p r := by unfold period; omega

theorem orient (a : α) (P Q R S X : List α) (le : P.length ≤ R.length)
    (ok : P ++ (X ++ Q) = R ++ (X ++ S)) :
    ∃ V : List α, V.length = period P.length R.length ∧
      ∀ k, P ++ (copies V k ++ X) ++ Q = R ++ (copies V k ++ X) ++ S := by
  by_cases eq : P.length = R.length
  · obtain ⟨rfl,same⟩ := List.append_inj ok eq
    obtain rfl := List.append_cancel_left same
    exact ⟨[a], by simp [period], fun _ => rfl⟩
  let V := R.drop P.length
  have takes := congrArg (List.take P.length) ok
  rw [List.take_left, List.take_append_of_le_length le] at takes
  have full : R = P ++ V := by simpa only [← takes] using (List.take_append_drop P.length R).symm
  rw [full, List.append_assoc] at ok
  have step := List.append_cancel_left ok
  refine ⟨V, by simp only [V,List.length_drop,period]; omega, fun k => ?_⟩
  rw [full]
  simp only [List.append_assoc]
  apply congrArg (P ++ ·)
  induction k with
  | zero => simpa [copies] using step
  | succ k ih =>
    have cons : copies V (k+1) = V ++ copies V k := by simp [copies, List.replicate_succ]
    rw [cons]
    simp only [List.append_assoc]
    exact congrArg (V ++ ·) ih

theorem pumpWord (a : α) (P Q R S X : List α)
    (ok : P ++ (X ++ Q) = R ++ (X ++ S)) :
    ∃ V : List α, V.length = period P.length R.length ∧
      ∀ k, P ++ (copies V k ++ X) ++ Q = R ++ (copies V k ++ X) ++ S := by
  rcases Nat.le_total P.length R.length with h|h
  · exact orient a _ _ _ _ _ h ok
  · obtain ⟨V,d,e⟩ := orient a _ _ _ _ _ h ok.symm
    exact ⟨V, by rw [d]; unfold period; omega, fun k => (e k).symm⟩

/-- The two contexts of a single occurrence inside a pattern. -/
structure Cut (A : Pattern α) (i : ℕ) where
  before : Pattern α
  after : Pattern α
  split : A = before ++ var i :: after
  freshL : i ∉ occurrences before
  freshR : i ∉ occurrences after
  uniqueL : (occurrences before).Nodup

theorem hasCut {A : Pattern α} {i : ℕ}
    (once : (occurrences A).Nodup) (mem : i ∈ occurrences A) : Nonempty (Cut A i) := by
  have occ : var i ∈ A := by
    obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp mem
    cases x with
    | inl x => contradiction
    | inr j => have : j = i := Option.some.inj h; exact this ▸ hx
  obtain ⟨P,Q,rfl⟩ := List.mem_iff_append.mp occ
  rw [occurrences_append, occurrences_var, List.nodup_append, List.nodup_cons] at once
  exact ⟨⟨P,Q,rfl, fun h => once.2.2 i h i (by simp) rfl,once.2.1.1, once.1⟩⟩

structure Port (D : WordEquation α) (i : ℕ) where
  lhs : Cut D.left i
  rhs : Cut D.right i

variable {D : WordEquation α} {i j : ℕ}

theorem hasPort (strict : D.IsStrictlyRegular) (mem : i ∈ D.variables) : Nonempty (Port D i) := by
  have left : i ∈ occurrences D.left :=
    (List.mem_append.mp mem).elim id strict.2.mem_iff.mpr
  obtain ⟨lhs⟩ := hasCut strict.1 left
  obtain ⟨rhs⟩ := hasCut (strict.2.nodup strict.1) (strict.2.mem_iff.mp left)
  exact ⟨⟨lhs,rhs⟩⟩


def replace (σ : ℕ → List α) (i : ℕ) (x : List α) : ℕ → List α :=
  fun j => if j = i then x else σ j

theorem Cut.fixed {A : Pattern α} (c : Cut A i) (σ : ℕ → List α) (x : List α) :
    substitute (replace σ i x) A = substitute σ c.before ++ (x ++ substitute σ c.after) := by
  have aux (B : Pattern α) (no : i ∉ occurrences B) : substitute (replace σ i x) B = substitute σ B :=
    substitute_congr (fun t ht => ite_eq_right (show t ≠ i from fun h => no (h ▸ ht)))
  simp only [c.split,substitute_append,substitute_var,aux _ c.freshL,aux _ c.freshR]
  simp [replace]

def Port.step (p : Port D i) (σ : ℕ → List α) : ℕ :=
  period (substitute σ p.lhs.before).length (substitute σ p.rhs.before).length

theorem Port.pos (p : Port D i) (σ : ℕ → List α) : 0 < p.step σ := period_pos _ _

theorem Port.powers (a : α) (p : Port D i) (sol : D.IsSolution σ) :
    ∃ V, V.length = p.step σ ∧ ∀ k, D.IsSolution (replace σ i (copies V k ++ σ i)) := by
  have e : substitute σ p.lhs.before ++ (σ i ++ substitute σ p.lhs.after) =
      substitute σ p.rhs.before ++ (σ i ++ substitute σ p.rhs.after) := by
    simpa only [WordEquation.IsSolution,p.lhs.split,p.rhs.split,substitute_append,substitute_var] using sol
  obtain ⟨V,l,h⟩ := pumpWord a _ _ _ _ _ e
  refine ⟨V,l,fun k => ?_⟩
  rw [WordEquation.IsSolution,p.lhs.fixed σ,p.rhs.fixed σ]
  simpa only [List.append_assoc] using h k

theorem Port.advance (a : α) (p : Port D i) (sol : D.IsSolution σ) {m : ℕ} (dv : p.step σ ∣ m) :
    ∃ τ, D.IsSolution τ ∧ (τ i).length = (σ i).length + m ∧ ∀ j, j ≠ i → τ j = σ j := by
  obtain ⟨k,rfl⟩ := dv
  obtain ⟨V,l,h⟩ := p.powers a sol
  refine ⟨_,h k,?_,fun j hj => ite_eq_right hj⟩
  simp only [replace, ↓reduceIte, List.length_append, copies_length,l]
  rw [Nat.mul_comm,Nat.add_comm]

/-- Equalities avoiding the named variable, with no matching restriction. -/
def avoids (c : List (ℕ × ℕ)) (i : ℕ) : Prop := ∀ e ∈ c, e.1 ≠ i ∧ e.2 ≠ i

def single (D : WordEquation α) (c : List (ℕ × ℕ)) : EqualLengthSystem α := ⟨[D],c⟩

theorem single_iff {c : List (ℕ × ℕ)} : (single D c).IsSolution σ ↔
    D.IsSolution σ ∧ ∀ e ∈ c, (σ e.1).length = (σ e.2).length := by
  simp [single,EqualLengthSystem.IsSolution]

variable {c : List (ℕ × ℕ)}

theorem freePowers (a : α) (p : Port D i) (free : avoids c i)
    (sol : (single D c).IsSolution σ) :
    ∃ V, V.length = p.step σ ∧ ∀ k, (single D c).IsSolution (replace σ i (copies V k ++ σ i)) := by
  obtain ⟨eq,side⟩ := single_iff.mp sol
  obtain ⟨V,l,h⟩ := p.powers a eq
  refine ⟨V,l,fun k => single_iff.mpr ⟨h k, fun e he => ?_⟩⟩
  simp only [replace,ite_eq_right (free e he).1,ite_eq_right (free e he).2,side e he]

/-- Beyond any bound, retaining every other individual word. -/
theorem unbounded (a : α) (strict : D.IsStrictlyRegular) (mem : i ∈ D.variables)
    (free : avoids c i) (sol : (single D c).IsSolution σ) (b : ℕ) :
    ∃ τ, (single D c).IsSolution τ ∧ b < (τ i).length ∧ ∀ j, j ≠ i → τ j = σ j := by
  obtain ⟨p⟩ := hasPort strict mem
  obtain ⟨V,l,h⟩ := freePowers a p free sol
  refine ⟨_,h (b+1),?_,fun j hj => ite_eq_right hj⟩
  simp only [replace, ↓reduceIte, List.length_append, copies_length,l]
  have := Nat.le_mul_of_pos_right (b+1) (p.pos σ)
  omega

theorem noCopy (a : α) (strict : D.IsStrictlyRegular) (mem : i ∈ D.variables)
    (free : avoids c i) (sol : (single D c).IsSolution σ) (different : j ≠ i) :
    ∃ τ, (single D c).IsSolution τ ∧ (τ j).length < (τ i).length := by
  obtain ⟨τ,h,lt,fixed⟩ := unbounded a strict mem free sol (σ j).length
  exact ⟨τ,h,by rw [fixed j different]; exact lt⟩


theorem deltaLength {A : Pattern α} (once : (occurrences A).Nodup)
    (fixed : ∀ t, t ≠ i → τ t = σ t) {m : ℕ} (changed : (τ i).length = (σ i).length + m) :
    (substitute τ A).length = (substitute σ A).length + if i ∈ occurrences A then m else 0 := by
  have stable (B : Pattern α) (absent : i ∉ occurrences B) : substitute τ B = substitute σ B :=
    substitute_congr (fun t ht => fixed t (fun h => absent (h ▸ ht)))
  by_cases h : i ∈ occurrences A
  · obtain ⟨q⟩ := hasCut once h
    rw [ite_eq_left h]
    simp only [q.split,substitute_append,substitute_var,stable _ q.freshL,stable _ q.freshR,
      List.length_append,changed]
    omega
  · simp only [ite_eq_right h,stable _ h,Nat.add_zero]

/-- The position of i relative to j is the same on both sides. -/
def Ordered (i : ℕ) (q : Port D j) : Prop :=
  i ∈ occurrences q.lhs.before ↔ i ∈ occurrences q.rhs.before

theorem sameStep (q : Port D j) (order : Ordered i q) (fixed : ∀ t, t ≠ i → τ t = σ t)
    {m : ℕ} (changed : (τ i).length = (σ i).length + m) : q.step τ = q.step σ := by
  unfold Port.step
  rw [deltaLength q.lhs.uniqueL fixed changed,deltaLength q.rhs.uniqueL fixed changed]
  unfold Ordered at order
  simp only [order,period]
  omega

/-- A pair of variables in the same order can be lengthened together.
Any common multiple of their two initial periods works. -/
theorem pumpPair (a : α) (p : Port D i) (q : Port D j) (distinct : i ≠ j)
    (order : Ordered i q) (restI : avoids c i) (restJ : avoids c j)
    (sol : (single D ((i,j)::c)).IsSolution σ) (k : ℕ) :
    let m := Nat.lcm (p.step σ) (q.step σ) * k
    ∃ τ, (single D ((i,j)::c)).IsSolution τ ∧ (τ i).length = (σ i).length + m ∧
      (τ j).length = (σ j).length + m ∧ ∀ t, t ≠ i → t ≠ j → τ t = σ t := by
  intro m
  obtain ⟨eq,side⟩ := single_iff.mp sol
  rw [List.forall_mem_cons] at side
  have divI : p.step σ ∣ m := Nat.dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_mul_right _ k)
  have divJ : q.step σ ∣ m := Nat.dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_mul_right _ k)
  obtain ⟨u,hU,lenU,fu⟩ := p.advance a eq divI
  rw [← sameStep q order fu lenU] at divJ
  obtain ⟨v,hV,lenV,fv⟩ := q.advance a hU divJ
  rw [fu j distinct.symm] at lenV
  have li : (v i).length = (σ i).length + m := by rwa [fv i distinct]
  have unchanged (t) (ni : t ≠ i) (nj : t ≠ j) : v t = σ t := (fv t nj).trans (fu t ni)
  refine ⟨v,single_iff.mpr ⟨hV,?_⟩,li,lenV,unchanged⟩
  rw [List.forall_mem_cons]
  exact ⟨li.trans ((congrArg (· + m) side.1).trans lenV.symm),fun e he => by
    rw [unchanged _ (restI e he).1 (restJ e he).1,unchanged _ (restI e he).2 (restJ e he).2,side.2 e he]⟩

theorem pairStepPos (p : Port D i) (q : Port D j) (σ : ℕ → List α) :
    0 < Nat.lcm (p.step σ) (q.step σ) := Nat.lcm_pos (p.pos σ) (q.pos σ)


/-- Equalities may be written either way and may be repeated.
Ignore loops when counting distinct neighbors. -/
def adjacent (c : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u,v) ∈ c ∨ (v,u) ∈ c)

def Matching (c : List (ℕ × ℕ)) : Prop :=
  ∀ u v w, adjacent c u v → adjacent c u w → v = w

theorem adjacent.flip {u v : ℕ} (h : adjacent c u v) : adjacent c v u :=
  ⟨h.1.symm,Or.symm h.2⟩

theorem shortClass (matching : Matching c) (u : ℕ) :
    ∃ p, ∀ e ∈ c, (e.1 = u ∨ e.1 = p) ↔ (e.2 = u ∨ e.2 = p) := by
  by_cases h : ∃ v, adjacent c u v
  · obtain ⟨p,hp⟩ := h
    have touch (x y : ℕ) (edge : adjacent c x y) (hx : x = u ∨ x = p) : y = u ∨ y = p := by
      rcases hx with rfl|rfl
      · exact Or.inr (matching _ _ _ edge hp)
      · exact Or.inl (matching _ _ _ edge hp.flip)
    refine ⟨p,?_⟩
    rintro ⟨x,y⟩ he
    change (x = u ∨ x = p) ↔ (y = u ∨ y = p)
    by_cases eq : x = y
    · rw [eq]
    have edge : adjacent c x y := ⟨eq,Or.inl he⟩
    exact ⟨touch _ _ edge,touch _ _ edge.flip⟩
  · refine ⟨u,?_⟩
    rintro ⟨x,y⟩ he
    by_cases eq : x = y
    · simp [eq]
    have edge : adjacent c x y := ⟨eq,Or.inl he⟩
    have left : x ≠ u := fun h' => h ⟨y,h' ▸ edge⟩
    have right : y ≠ u := fun h' => h ⟨x,h' ▸ edge.flip⟩
    simp [left,right]

theorem replaceAbsent (sol : D.IsSolution σ) (missing : i ∉ D.variables) (z : List α) :
    D.IsSolution (replace σ i z) := by
  have same (A : Pattern α) (h : i ∉ occurrences A) : substitute (replace σ i z) A = substitute σ A :=
    substitute_congr (fun t ht => ite_eq_right (show t ≠ i from fun eq => h (eq ▸ ht)))
  exact (same _ fun h => missing (List.mem_append_left _ h)).trans
    (sol.trans (same _ fun h => missing (List.mem_append_right _ h)).symm)

theorem pumpOrAbsent (a : α) (strict : D.IsStrictlyRegular)
    (sol : D.IsSolution σ) (p b : ℕ) :
    ∃ τ, D.IsSolution τ ∧ b < (τ p).length ∧ ∀ t, t ≠ p → τ t = σ t := by
  by_cases hp : p ∈ D.variables
  · obtain ⟨t,ok,len,fixed⟩ := unbounded a strict hp (c := []) (by simp [avoids])
      (single_iff.mpr ⟨sol,by simp⟩) b
    exact ⟨t,(single_iff.mp ok).1,len,fixed⟩
  · exact ⟨_,replaceAbsent sol hp (List.replicate (b+1) a), by simp [replace],
      fun t ht => ite_eq_right ht⟩

/-- An external name u has at most one neighbor p. It can follow that
neighbor to arbitrary length. No other words have to change. -/
theorem external (a : α) (strict : D.IsStrictlyRegular) (matching : Matching c)
    (sol : (single D c).IsSolution σ) {u : ℕ} (out : u ∉ D.variables) (b : ℕ) :
    ∃ p τ, (single D c).IsSolution τ ∧ b < (τ u).length ∧
      ∀ t, t ≠ u → t ≠ p → τ t = σ t := by
  obtain ⟨p,cls⟩ := shortClass matching u
  obtain ⟨eq,side⟩ := single_iff.mp sol
  obtain ⟨s,hs,len,stable⟩ := pumpOrAbsent a strict eq p b
  let τ := replace s u (s p)
  have hit (t : ℕ) (h : t = u ∨ t = p) : τ t = s p := by
    rcases h with rfl|rfl <;> simp [τ,replace]
  have miss (t : ℕ) (hu : t ≠ u) (hp : t ≠ p) : τ t = σ t :=
    (show τ t = s t from ite_eq_right hu).trans (stable t hp)
  refine ⟨p,τ,single_iff.mpr ⟨replaceAbsent hs out (s p), fun e he => ?_⟩,
    by rw [hit _ (Or.inl rfl)]; exact len,miss⟩
  by_cases h : e.1 = u ∨ e.1 = p
  · rw [hit _ h,hit _ ((cls e he).mp h)]
  · have h' := mt (cls e he).mpr h
    rw [miss _ (fun a => h (.inl a)) (fun b => h (.inr b)),
      miss _ (fun a => h' (.inl a)) (fun b => h' (.inr b)), side e he]

def wrap (U : Pattern α) (D : WordEquation α) : WordEquation α :=
  ⟨U ++ D.left,U ++ D.right⟩

theorem unwrap (U : Pattern α) :
    (single (wrap U D) c).IsSolution σ ↔ (single D c).IsSolution σ := by
  simp [single_iff,WordEquation.IsSolution,wrap]

/-- The wrapper is the external tautology U V W = U V W, followed
by any fresh strictly regular equation. Only U needs to be absent
from the appended equation. -/
theorem blackBox (a : α) (strict : D.IsStrictlyRegular) (matching : Matching c)
    {u v w : ℕ} (out : u ∉ D.variables) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (sol : (single (wrap [var u,var v,var w] D) c).IsSolution σ) (b : ℕ) :
    ∃ τ, (single (wrap [var u,var v,var w] D) c).IsSolution τ ∧ b < (τ u).length ∧
      ((τ v).length < (τ u).length ∨ (τ w).length < (τ u).length) := by
  obtain ⟨p,τ,h,lt,fixed⟩ := external a strict matching ((unwrap _).mp sol) out
    (max b (max (σ v).length (σ w).length))
  refine ⟨τ,(unwrap _).mpr h,by omega,?_⟩
  by_cases hv : v = p
  · right
    rw [fixed _ uw.symm (by omega)]
    omega
  · left
    rw [fixed _ uv.symm hv]
    omega

#print axioms substitute_nil
#print axioms substitute_letter
#print axioms substitute_var
#print axioms substitute_append
#print axioms occurrences_nil
#print axioms occurrences_letter
#print axioms occurrences_var
#print axioms occurrences_append
#print axioms occurrences_map_var
#print axioms substitute_congr
#print axioms copies_length
#print axioms period_pos
#print axioms orient
#print axioms pumpWord
#print axioms hasCut
#print axioms hasPort
#print axioms Cut.fixed
#print axioms Port.pos
#print axioms Port.powers
#print axioms Port.advance
#print axioms single_iff
#print axioms freePowers
#print axioms unbounded
#print axioms noCopy
#print axioms deltaLength
#print axioms sameStep
#print axioms pumpPair
#print axioms pairStepPos
#print axioms adjacent.flip
#print axioms shortClass
#print axioms replaceAbsent
#print axioms pumpOrAbsent
#print axioms external
#print axioms unwrap
#print axioms blackBox

end Fan
end WordEquations
