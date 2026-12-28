import Track
namespace Depth170
open ProofSystems FregeModP
variable {q h D d : ℕ} {V : Type} {G H : System q}


def supply (n : ℕ) : Rule q :=
  ⟨[],clock n,fun x _ => (clockTrue n x).1⟩

def add (n : ℕ) (r : Rule q) : Rule q :=
  ⟨clock n :: r.premises, r.conclusion, fun x sat =>
    r.sound x (fun A m => sat A (List.mem_cons_of_mem _ m))⟩

def system (h D : ℕ) (G H : System q) : System q :=
  supply h :: supply D :: (G.map (add h) ++ H.map (add D))

theorem extend {ps : List (Formula q V)} {A : (Formula q V)} (p : Pattern ps A) (X : (Formula q V)) :
    Pattern (X::ps) A := by
  cases p with
  | gate U W => exact .gate U W
  | input m => exact .input (List.mem_cons_of_mem _ m)
  | rearrange m s => exact .rearrange (List.mem_cons_of_mem _ m) s
  | cut T m n a b => exact .cut T (List.mem_cons_of_mem _ m) (List.mem_cons_of_mem _ n) a b

theorem stillEarly (hpos : h > 0) (small : d < D) (early : Used G d V) :
    Used (system h D G H) d V := by
  intro r m σ depths
  simp only [system, List.mem_cons, List.mem_append,List.mem_map] at m
  rcases m with rfl | rfl | ⟨a,m,rfl⟩ | ⟨a,m,rfl⟩
  · simp only [supply, clockSubst]
    cases h with
    | zero => omega
    | succ n => exact .gate _ _
  · simp only [supply, clockSubst]
    cases D with
    | zero => omega
    | succ n => exact .gate _ _
  · simp only [add, List.map_cons] at depths ⊢
    exact extend (early a m σ (fun _ e => depths _ (List.mem_cons_of_mem _ e))) _
  · exact (Nat.not_le.mpr small (blocked σ _ (n := D) List.mem_cons_self depths)).elim

theorem post {Φ : CNF V} {L : List (Formula q V)} (hpos : h > 0) (small : d < D)
    (early : Used G d V) (nonempty : ∀ C ∈ Φ, C ≠ [])
    (p : (system h D G H).Refutation Φ d L) :
    ∃ Q, Resolution.Refutation Φ Q ∧ Q.length ≤ proofSize L :=
  transfer (stillEarly hpos small early) nonempty p

theorem move {H K : System q} {L : List (Formula q V)} {n : ℕ} {P : (Formula q V) → Prop}
    (gate : supply n ∈ K) (incl : ∀ r ∈ H, add n r ∈ K)
    (orig : Derivation (H.Infers P) L) :
    Derivation (K.Infers P) (L ++ [clock n]) := by
  induction orig with
  | nil =>
    have step := System.Infers.rule (F := K) (Hypothesis := P) (fun _ => .const true) gate
    simp only [supply, List.map_nil, clockSubst] at step
    exact .cons .nil step (List.nil_subset _)
  | @cons prev ps C _ rule sub ih =>
    simp only [List.cons_append]
    cases rule with
    | hypothesis m => exact .cons ih (.hypothesis m) (List.nil_subset _)
    | modAxiom m => exact .cons ih (.modAxiom m) (List.nil_subset _)
    | rule σ m =>
      have step := System.Infers.rule (F := K) (Hypothesis := P) σ (incl _ m)
      simp only [add, List.map_cons, clockSubst] at step
      refine .cons ih step ?_
      intro A e
      rcases List.mem_cons.mp e with rfl | yes
      · exact List.mem_append.mpr (.inr List.mem_cons_self)
      exact List.mem_append.mpr (.inl (sub yes))

theorem complete (ok : H.Complete) : (system h D G H).Complete := by
  intro Γ A plain sound
  obtain ⟨L,deriv,m,free⟩ := ok Γ A plain sound
  have allow (r) (yes : r ∈ H) : add D r ∈ system h D G H :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨_,yes,rfl⟩))))
  refine ⟨_,move (List.mem_cons_of_mem _ List.mem_cons_self) allow deriv,
    List.mem_append.mpr (.inl m), ?_⟩
  intro B e
  rcases List.mem_append.mp e with f | f
  · exact free B f
  have eq := List.mem_singleton.mp f
  subst B
  exact (clockTrue D (fun _ : ℕ => false) (q := q)).2

theorem later {Φ : CNF V} {L : List (Formula q V)} (p : H.Refutation Φ d L) :
    (system h D G H).Refutation Φ (max d D) (L ++ [clock D]) ∧
    proofSize (L ++ [clock D]) = proofSize L + (clock D : (Formula q V)).size := by
  have allow (r) (yes : r ∈ H) : add D r ∈ system h D G H :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨_,yes,rfl⟩))))
  refine ⟨⟨move (List.mem_cons_of_mem _ List.mem_cons_self) allow p.derivation,
    List.mem_append.mpr (.inl p.false_mem), ?_⟩,by simp [proofSize]⟩
  intro B e
  rcases List.mem_append.mp e with f | f
  · exact Nat.le_trans (p.depth_le _ f) (Nat.le_max_left _ _)
  have eq := List.mem_singleton.mp f
  subst B
  rw [exactClock]
  exact Nat.le_max_right _ _

theorem absent {Φ : CNF V} {L : List (Formula q V)} (first : d < h) (order : h ≤ D)
    (nonempty : ∀ C ∈ Φ, C ≠ []) (p : (system h D G H).Refutation Φ d L) : False := by
  have unopened {A B : Formula q V} : Good Φ [] (.and A B) := by
    constructor
    · intro X Y eq; cases eq
    · intro E eq; cases E <;> cases eq
  have scan {M : List (Formula q V)}
      (deriv : Derivation ((system h D G H).Infers fun A => ∃ C ∈ Φ, A.IsClause C) M)
      (cap : ∀ B ∈ M, B.depth ≤ d) : ∀ A ∈ M, Good Φ [] A := by
    induction deriv with
    | nil => intro _ m; cases m
    | @cons tail ps A _ infer sub ih =>
      have earlier (B) (m : B ∈ tail) := cap B (List.mem_cons_of_mem _ m)
      intro B mem
      rcases List.mem_cons.mp mem with rfl | r
      · cases infer with
        | hypothesis c =>
          obtain ⟨C,m,w⟩ := c
          exact original m (nonempty C m) w
        | modAxiom ax => exact automatic ax
        | @rule r σ m =>
          have bounds (X) (e : X ∈ r.premises.map (Formula.subst σ)) := earlier X (sub e)
          simp only [system,List.mem_cons,List.mem_append,List.mem_map] at m
          rcases m with rfl | rfl | ⟨a,_,rfl⟩ | ⟨a,_,rfl⟩
          · simp only [supply,clockSubst]
            cases h with
            | zero => omega
            | succ n => exact unopened
          · simp only [supply,clockSubst]
            cases D with
            | zero => omega
            | succ n => exact unopened
          · have := blocked σ _ (n := h) List.mem_cons_self bounds
            omega
          · have := blocked σ _ (n := D) List.mem_cons_self bounds
            omega
      exact ih earlier _ r
  obtain ⟨_,m,_⟩ := (scan p.derivation p.depth_le _ p.false_mem).2 none rfl
  cases m

#print axioms absent
#print axioms stillEarly
#print axioms post
#print axioms move
#print axioms complete
#print axioms later
end Depth170
