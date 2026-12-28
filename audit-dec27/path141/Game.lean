namespace Path141
open TractableCSP Var
variable {k : ℕ}

def number : Var k → Fin (2*k+1)
  | .x i _ _ => ⟨i, by omega⟩
  | .a i _ _ => ⟨i+k, by omega⟩

theorem number_inj : Function.Injective (number (k := k)) := by
  intro u v eq
  cases u <;> cases v <;> simp [number, Fin.ext_iff] at eq ⊢ <;> omega

noncomputable instance (k : ℕ) : Fintype (Var k) := Fintype.ofInjective _ number_inj

def binary (i : Fin 4) : D → D → Prop :=
  if i = 0 then left else if i = 1 then right else if i = 2 then choose else link

def lang : ConstraintLanguage D :=
  ⟨4, fun _ => 2, fun i => {t | binary i (t 0) (t 1)}⟩

theorem arity_two (i : Fin lang.size) : lang.arity i = 2 := rfl

def maximum (t : Fin 2 → D) : D := join (t 0) (t 1)

theorem maximum_poly : IsPolymorphism lang maximum := by
  intro i t ht
  change Fin 2 → Fin 2 → D at t
  have closed : MaxClosed (binary i) := by
    unfold binary
    split
    · exact max_closed.1
    split
    · exact max_closed.2.1
    split
    · exact max_closed.2.2.1
    · exact max_closed.2.2.2
  exact closed (t 0 0) (t 0 1) (t 1 0) (t 1 1) (ht 0) (ht 1)

theorem maximum_taylor : IsTaylor maximum := by
  refine ⟨le_rfl, fun i => ⟨fun j => decide (j = i), fun j => decide (j ≠ i), by simp, by simp, ?_⟩⟩
  intro x y
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  · exact max_laws.2 x y
  · exact max_laws.2 y x

theorem tractable : Tractable lang := ⟨2, maximum, maximum_poly, maximum_taylor⟩

def pair {α : Type} (p q : α) (i : Fin 2) : α := if i = 0 then p else q
def edge (i : Fin 4) (u v : Var k) : Constraint lang (Var k) := ⟨i, pair u v⟩

def game (hk : 3 ≤ k) : Instance lang (Var k) :=
  edge 0 (x 1 (by omega) (by omega)) (a 2 (by omega) (by omega)) ::
  edge 1 (x k (by omega) (by omega)) (a (k-1) (by omega) (by omega)) ::
  (List.ofFn (fun i : Fin (k-2) =>
    edge 2 (a (i.val+2) (by omega) (by omega)) (x (i.val+2) (by omega) (by omega))) ++
   List.ofFn (fun i : Fin (k-3) =>
    edge 3 (a (i.val+2) (by omega) (by omega)) (a (i.val+2+1) (by omega) (by omega))))

theorem game_size (hk : 3 ≤ k) : (game hk).length = 2*k-3 := by
  simp only [game, List.length_cons, List.length_append, List.length_ofFn]
  omega

def Checks (y : Part k) (c : Constraint lang (Var k)) : Prop :=
  ∀ t, (∀ j, y (c.2 j) = some (t j)) → t ∈ lang.rel c.1

theorem checks_edge (y : Part k) (i : Fin 4) (u v : Var k) :
    Checks y (edge i u v) ↔ test (binary i) (y u) (y v) := by
  change (∀ t : Fin 2 → D, (∀ j : Fin 2, y (pair u v j) = some (t j)) → binary i (t 0) (t 1)) ↔ _
  constructor
  · intro h b c hb hc
    apply h (pair b c)
    intro j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · exact hb
    · exact hc
  · intro h t e
    exact h (t 0) (t 1) (e 0) (e 1)

theorem checks_game (hk : 3 ≤ k) (y : Part k) : (∀ c ∈ game hk, Checks y c) ↔ Legal hk y := by
  have allFn {n : ℕ} (f : Fin n → Constraint lang (Var k)) :
      (∀ c ∈ List.ofFn f, Checks y c) ↔ ∀ i, Checks y (f i) := by
    constructor
    · exact fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro h c hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      exact h i
  simp only [game, List.forall_mem_cons, List.forall_mem_append, allFn, checks_edge]
  constructor
  · rintro ⟨l,r,inner,step⟩
    refine ⟨l,r,?_,?_⟩
    · intro i lo hi
      have e : i-2+2 = i := by omega
      simpa only [e, show binary 2 = choose from rfl] using inner ⟨i-2, by omega⟩
    · intro i lo hi
      have e : i-2+2 = i := by omega
      simpa only [e, show binary 3 = link from rfl] using step ⟨i-2, by omega⟩
  · intro h
    exact ⟨h.start,h.finish,fun i => h.inner (i.val+2) (by omega) (by omega),
      fun i => h.step (i.val+2) (by omega) (by omega)⟩

theorem partial_iff (hk : 3 ≤ k) (m : ℕ) (y : Part k) :
    y ∈ partialSolutions m (game hk) ↔ (vars y).card ≤ m ∧ Legal hk y :=
  and_congr_right fun _ => checks_game hk y

theorem good_iff (hk : 3 ≤ k) (s : Var k → D) :
    PathTest.good (game hk) s ↔ Legal hk (fun v => some (s v)) := by
  rw [← checks_game]
  constructor
  · intro good c hc t ht
    have e : t = fun j => s (c.2 j) := funext fun j => (Option.some.inj (ht j)).symm
    exact e.symm ▸ good c hc
  · intro h c hc
    exact h c hc _ (fun _ => rfl)

#print axioms number_inj
#print axioms arity_two
#print axioms maximum_poly
#print axioms maximum_taylor
#print axioms tractable
#print axioms game_size
#print axioms checks_edge
#print axioms checks_game
#print axioms partial_iff
#print axioms good_iff
end Path141
