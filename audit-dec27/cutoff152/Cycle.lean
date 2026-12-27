import Std

/-!
A cyclic relabeling repairs the weak threshold in note 152, Appendix B.
Use duplicate-free lists for finite witness sets on an enumeration Fin k.
All translations are local to the comparison formula and its selector bits.
-/

namespace Cycle152

variable {k q r : Nat}

def AtLeast (q : Nat) (P : Fin k → Prop) : Prop :=
  ∃ J : List (Fin k), J.Nodup ∧ k ≤ q * J.length ∧ ∀ j ∈ J, P j

def Often (q : Nat) (P : Fin k → Prop) : Prop :=
  ∃ J : List (Fin k), J.Nodup ∧ k < q * J.length ∧ ∀ j ∈ J, P j

def shift (j : Fin k) (t : Nat) : Fin k :=
  ⟨(j.val + t) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

def widen (P : Fin k → Prop) (j : Fin k) : Prop := P j ∨ P (shift j 1)

theorem cycle_hits (x y : Fin k) : ∃ t, shift x t = y := by
  refine ⟨k - x.val + y.val, Fin.ext ?_⟩
  change (x.val + (k - x.val + y.val)) % k = y.val
  rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt x.isLt), Nat.add_mod_left, Nat.mod_eq_of_lt y.isLt]

theorem boundary (J : List (Fin k)) (nonempty : 0 < J.length) (proper : J.length < k) :
    ∃ i, i ∉ J ∧ shift i 1 ∈ J := by
  apply Classical.byContradiction
  intro noStep
  have full : List.finRange k ⊆ J := by
    intro x _
    apply Classical.byContradiction
    intro missing
    have misses : ∀ t, shift x t ∉ J := by
      intro t
      induction t with
      | zero =>
        have e : shift x 0 = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
        exact e.symm ▸ missing
      | succ t ih =>
        have e : shift (shift x t) 1 = shift x (t+1) := by
          apply Fin.ext
          change ((x.val + t) % k + 1) % k = (x.val + (t + 1)) % k
          rw [Nat.mod_add_mod, Nat.add_assoc]
        exact fun h => noStep ⟨_, ih, e.symm ▸ h⟩
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos nonempty
    obtain ⟨t, eq⟩ := cycle_hits x y
    exact misses t (eq.symm ▸ hy)
  have many := (List.nodup_finRange k).length_le_of_subset full
  rw [List.length_finRange] at many
  exact Nat.not_le_of_lt proper many

theorem strict (hk : 0 < k) (hq : 2 ≤ q) {P : Fin k → Prop}
    (h : AtLeast q P) : Often q (widen P) := by
  obtain ⟨J, unique, size, ok⟩ := h
  by_cases enough : k < q * J.length
  · exact ⟨J, unique, enough, fun i hi => .inl (ok i hi)⟩
  have pos : 0 < J.length := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le hk size)
  have proper : J.length < k := by
    have := Nat.mul_le_mul_right J.length hq
    omega
  obtain ⟨i, fresh, next⟩ := boundary J pos proper
  refine ⟨i :: J, List.nodup_cons.mpr ⟨fresh, unique⟩, ?_, ?_⟩
  · rw [List.length_cons, Nat.mul_succ]
    omega
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | old
    · exact .inr (ok _ next)
    · exact .inl (ok _ old)

def Expands (q : Nat) (E : Fin k → Fin r → Fin k) : Prop :=
  ∀ P Q, Often q P → Often q Q → ∃ i l, P i ∧ Q (E i l)

def choose (b : Bool) (i : Fin k) := if b then shift i 1 else i

theorem widen_iff (P : Fin k → Prop) (i : Fin k) :
    widen P i ↔ ∃ b, P (choose b i) := by
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨b, h⟩
    cases b
    · exact .inl h
    · exact .inr h

/-- Four candidate edges per original edge. Either threshold can be met exactly. -/
theorem closed_graph (hk : 0 < k) (hq : 2 ≤ q) {E : Fin k → Fin r → Fin k}
    (edge : Expands q E) (P Q : Fin k → Prop) (hP : AtLeast q P) (hQ : AtLeast q Q) :
    ∃ i l b c, P (choose b i) ∧ Q (choose c (E i l)) := by
  obtain ⟨i, l, hp, hq'⟩ := edge _ _ (strict hk hq hP) (strict hk hq hQ)
  obtain ⟨b, hb⟩ := (widen_iff P i).mp hp
  obtain ⟨c, hc⟩ := (widen_iff Q _).mp hq'
  exact ⟨i, l, b, c, hb, hc⟩

/-- Keep the mismatch coordinate unchanged. Only the selector may be at equality. -/
theorem selector_only (hk : 0 < k) (hq : 2 ≤ q) {E : Fin k → Fin r → Fin k}
    (edge : Expands q E) (P Q : Fin k → Prop) (hP : Often q P) (hQ : AtLeast q Q) :
    ∃ i l c, P i ∧ Q (choose c (E i l)) := by
  obtain ⟨i, l, hp, hq'⟩ := edge _ _ hP (strict hk hq hQ)
  obtain ⟨c, hc⟩ := (widen_iff Q _).mp hq'
  exact ⟨i, l, c, hp, hc⟩

/-- The comparison part of Lemma B.6. The validity check is the same on both sides.
M i is the mismatch set for row i. H i tells which trials select that row. -/
theorem share (hk : 0 < k) (hq : 2 ≤ q) {E : Fin k → Fin r → Fin k}
    (edge : Expands q E) (valid : Prop) (a : Fin k → Prop) (M H : Fin k → Fin k → Prop)
    (distance : valid → ∀ i, (∃ j, M i j) → AtLeast q (M i))
    (success : ∀ i, a i → AtLeast q (H i)) (sound : ∀ i j, H i j → a i) :
    (valid ∧ ∃ i, a i ∧ ∃ j, M i j) ↔
    (valid ∧ ∃ j l b c i, M i (choose b j) ∧ H i (choose c (E j l))) := by
  constructor
  · rintro ⟨ok, i, ai, differs⟩
    obtain ⟨j, l, b, c, miss, hit⟩ :=
      closed_graph hk hq edge _ _ (distance ok i differs) (success i ai)
    exact ⟨ok, j, l, b, c, i, miss, hit⟩
  · rintro ⟨ok, j, l, b, c, i, miss, hit⟩
    exact ⟨ok, i, sound i _ hit, _, miss⟩

#print axioms cycle_hits
#print axioms boundary
#print axioms strict
#print axioms widen_iff
#print axioms closed_graph
#print axioms selector_only
#print axioms share
end Cycle152

namespace Cycle152

variable {k q r : Nat}

/-- A fixed left endpoint has a unique old endpoint for each choice of shift. -/
def undo (b : Bool) (i : Fin k) := if b then shift i (k-1) else i

theorem undo_choose (b : Bool) (i : Fin k) : undo b (choose b i) = i := by
  cases b
  · rfl
  · apply Fin.ext
    change ((i.val + 1) % k + (k - 1)) % k = i.val
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (Nat.zero_lt_of_lt i.isLt),
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

def augmented (E : Fin k → Fin r → Fin k) (j : Fin k) (l : Fin r × Bool × Bool) :=
  choose l.2.2 (E (undo l.2.1 j) l.1)

/-- The edge family is indexed from its actual left endpoint, with 4r choices. -/
theorem indexed (hk : 0 < k) (hq : 2 ≤ q) {E : Fin k → Fin r → Fin k}
    (edge : Expands q E) (P Q : Fin k → Prop) (hP : AtLeast q P) (hQ : AtLeast q Q) :
    ∃ j l, P j ∧ Q (augmented E j l) := by
  obtain ⟨i, l, b, c, hp, hq'⟩ := closed_graph hk hq edge P Q hP hQ
  refine ⟨choose b i, (l, b, c), hp, ?_⟩
  change Q (choose c (E (undo b (choose b i)) l))
  rw [undo_choose]
  exact hq'

/-- With only selector equality allowed, no fixed degree-one replacement can work in general. -/
theorem degree_one_fails (E : Fin 3 → Fin 3) :
    ∃ P Q : Fin 3 → Prop, Often 3 P ∧ AtLeast 3 Q ∧ ∀ i, P i → ¬Q (E i) := by
  have misses : ∀ x y : Fin 3, ∃ z, x ≠ z ∧ y ≠ z := by decide
  obtain ⟨z, hx, hy⟩ := misses (E 0) (E 1)
  refine ⟨fun i => i = 0 ∨ i = 1, fun i => i = z, ?_, ?_, ?_⟩
  · exact ⟨[0,1], by decide, by decide, by simp⟩
  · exact ⟨[z], by simp, by simp, by simp⟩
  · rintro i (rfl | rfl)
    · exact hx
    · exact hy

def entry (b : Bool) : Fin 3 := if b then 2 else 0

def demo (b c : Bool) (x : Fin 3) : Fin 3 :=
  if x = entry b then entry c else if x = 1 then entry (!c) else 1

theorem pair {P : Fin 3 → Prop} (h : Often 3 P) :
    ∃ x y, x ≠ y ∧ P x ∧ P y := by
  obtain ⟨J, unique, size, yes⟩ := h
  match J with
  | [] => simp at size
  | [_] => simp at size
  | x :: y :: _ =>
    exact ⟨x, y, fun e => (List.nodup_cons.mp unique).1 (by simp [e]),
      yes x (by simp), yes y (by simp)⟩

theorem demo_expands (b c : Bool) : Expands 3 (r := 1) (fun i _ => demo b c i) := by
  have inj : ∀ d e : Bool, ∀ x y : Fin 3, demo d e x = demo d e y → x = y := by decide
  have meet : ∀ u v z w : Fin 3, u ≠ v → z ≠ w → u = z ∨ u = w ∨ v = z ∨ v = w := by decide
  intro P Q hp hq
  obtain ⟨x, y, ne, px, py⟩ := pair hp
  obtain ⟨z, w, diff, qz, qw⟩ := pair hq
  have d : demo b c x ≠ demo b c y := fun h => ne (inj b c x y h)
  rcases meet _ _ _ _ d diff with e | e | e | e
  · exact ⟨x, 0, px, Eq.mpr (congrArg Q e) qz⟩
  · exact ⟨x, 0, px, Eq.mpr (congrArg Q e) qw⟩
  · exact ⟨y, 0, py, Eq.mpr (congrArg Q e) qz⟩
  · exact ⟨y, 0, py, Eq.mpr (congrArg Q e) qw⟩

/-- For each prescribed pair of Boolean shifts, some strict graph and closed singleton
sets require exactly that pair. The restriction to these four shifts is essential. -/
theorem each_shift_needed (b c : Bool) :
    ∃ E : Fin 3 → Fin 1 → Fin 3, Expands 3 E ∧
    AtLeast 3 (fun j : Fin 3 => j = 0) ∧
    ∀ d e i l, choose d i = 0 → choose e (E i l) = 0 → d = b ∧ e = c := by
  have unique : ∀ u v d e : Bool, ∀ i : Fin 3,
      choose d i = 0 → choose e (demo u v i) = 0 → d = u ∧ e = v := by decide
  exact ⟨fun i _ => demo b c i, demo_expands b c, ⟨[0], by decide, by decide, by simp⟩,
    fun d e i _ => unique b c d e i⟩

#print axioms undo_choose
#print axioms indexed
#print axioms degree_one_fails
#print axioms pair
#print axioms demo_expands
#print axioms each_shift_needed
end Cycle152
