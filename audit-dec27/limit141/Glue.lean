import TractableCSP.Multisorted

/-!
A binary gluing lemma over the original dependent assignment types.
Only the three-variable extension property, subdirectness, and the
size of closed subsets enter this part of the argument.
-/

noncomputable section
namespace TractableCSP.BinaryLimit
open Finset Classical

variable {ℓ b k r : ℕ} {V : Type} {A : V → Type} [∀ v, Alg ℓ (A v)]
  {I : Multisorted r A} {Z : Family A}

/-- A cell uses only the two named coordinates of a supported assignment. -/
def cell (Z : Family A) (u : V) (a : A u) (v : V) : Set (A v) :=
  {b | ∃ z ∈ Z {u, v}, z u = a ∧ z v = b}

omit [∀ v, Alg ℓ (A v)] in
theorem flip {u v : V} {a : A u} {c : A v} (h : c ∈ cell Z u a v) :
    a ∈ cell Z v c u := by
  obtain ⟨z, hz, hu, hv⟩ := h
  exact ⟨z, by rw [pair_comm]; exact hz, hv, hu⟩

theorem cell_closed (sd : Subdirect Z) (u : V) (a : A u) (v : V) :
    Closed (cell Z u a v) := by
  intro x hx
  choose z hz hu hv using hx
  exact ⟨w z, sd.closed _ z hz, w_eq_of_const hu, congrArg w (funext hv)⟩

theorem cell_nonempty (st : Stable b k Z) (sd : Subdirect Z) (level : 3 ≤ k)
    (u : V) (a : A u) (v : V) : (cell Z u a v).Nonempty := by
  obtain ⟨z, hz, hu⟩ := sd.through st (U := {u, v}) (card_le_two.trans (by omega)) (by simp) a
  exact ⟨z v, z, hz, hu, rfl⟩

/-- Values on T are supported together on every pair, including the diagonal. -/
def Fits (Z : Family A) (T : Finset V) (x : ∀ v, A v) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, x v ∈ cell Z u (x u) v

omit [∀ v, Alg ℓ (A v)] in
theorem next_value (st : Stable b k Z) (level : 3 ≤ k)
    (shape : ∀ u a v, (cell Z u a v).Subsingleton ∨ cell Z u a v = Set.univ)
    {T : Finset V} {x : ∀ v, A v} (fits : Fits Z T x) (w : V) :
    ∃ c, ∀ v ∈ T, c ∈ cell Z v (x v) w := by
  by_cases free : ∀ u ∈ T, cell Z u (x u) w = Set.univ
  · exact ⟨x w, fun v hv => by rw [free v hv]; trivial⟩
  push Not at free
  obtain ⟨u, hu, proper⟩ := free
  have unique := (shape u (x u) w).resolve_right proper
  obtain ⟨a, ha, hua, -⟩ := fits u hu u hu
  obtain ⟨y, hy, agree⟩ := st.extend ha (U := {u, w}) (by simp) (card_le_two.trans (by omega))
  have hc : y w ∈ cell Z u (x u) w := ⟨y, hy, (agree u (by simp)).trans hua, rfl⟩
  refine ⟨y w, fun v hv => ?_⟩
  obtain ⟨z, hz, hzu, hzv⟩ := fits u hu v hv
  obtain ⟨t, ht, same⟩ := st.extend hz (U := {u, v, w}) (by simp) (card_le_three.trans level)
  have ht' : t w ∈ cell Z u (x u) w :=
    ⟨t, st.restrict (by simp) ht, (same u (by simp)).trans hzu, rfl⟩
  exact ⟨t, st.restrict (by simp) ht, (same v (by simp)).trans hzv, unique ht' hc⟩

theorem fit_on (st : Stable b k Z) (sd : Subdirect Z) (level : 3 ≤ k)
    (shape : ∀ u a v, (cell Z u a v).Subsingleton ∨ cell Z u a v = Set.univ)
    (T : Finset V) : ∃ x, Fits Z T x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨st.nonempty.some, by simp [Fits]⟩
  | @insert w T fresh ih =>
    obtain ⟨x, fits⟩ := ih
    obtain ⟨c, hc⟩ := next_value st level shape fits w
    let y := Function.update x w c
    have same (v : V) (hv : v ∈ T) : y v = x v :=
      Function.update_of_ne (show v ≠ w from fun e => fresh (e ▸ hv)) c x
    have new (v : V) (hv : v ∈ T) : y w ∈ cell Z v (y v) w := by
      rw [same v hv]
      simpa only [y, Function.update_self] using hc v hv
    have diag (v : V) : y v ∈ cell Z v (y v) v := by
      obtain ⟨z, hz, eq⟩ := sd.onto v (y v)
      exact ⟨z, by simpa using hz, eq, eq⟩
    refine ⟨y, fun u hu v hv => ?_⟩
    rcases mem_insert.1 hu with rfl | inU <;> rcases mem_insert.1 hv with rfl | inV
    · exact diag _
    · exact flip (new v inV)
    · exact new u inU
    · rw [same u inU, same v inV]
      exact fits u inU v inV

theorem glue [Finite V] (binary : r ≤ 2) (family : StableFor b k I Z)
    (sd : Subdirect Z) (level : 3 ≤ k)
    (simple : ∀ v, ∀ C : Set (A v), Closed C → C.Nonempty → C.Subsingleton ∨ C = Set.univ) :
    I.Solvable := by
  have := Fintype.ofFinite V
  have shape := fun u a v => simple v _ (cell_closed sd u a v) (cell_nonempty family.stable sd level u a v)
  obtain ⟨x, fits⟩ := fit_on family.stable sd level shape univ
  refine ⟨x, fun c => ?_⟩
  have le := (I.scope_le c).trans binary
  suffices ∃ z ∈ Z (I.scope c), Agree (I.scope c) z x by
    obtain ⟨z, hz, same⟩ := this
    exact I.depends c same (family.satisfies c hz)
  rcases Nat.eq_zero_or_pos #(I.scope c) with zero | pos
  · rw [card_eq_zero.1 zero]
    exact ⟨_, family.stable.nonempty.some_mem, by simp [Agree]⟩
  by_cases one : #(I.scope c) = 1
  · obtain ⟨u, hu⟩ := card_eq_one.1 one
    obtain ⟨z, hz, eq⟩ := sd.onto u (x u)
    rw [hu]
    exact ⟨z, hz, by simpa [Agree] using eq⟩
  obtain ⟨u, v, -, e⟩ := card_eq_two.1 (show #(I.scope c) = 2 by omega)
  obtain ⟨z, hz, hu, hv⟩ := fits u (mem_univ u) v (mem_univ v)
  rw [e]
  refine ⟨z, hz, fun t ht => ?_⟩
  rcases mem_insert.1 ht with rfl | ht
  · exact hu
  · rw [mem_singleton.1 ht]
    exact hv

#print axioms flip
#print axioms cell_closed
#print axioms cell_nonempty
#print axioms next_value
#print axioms fit_on
#print axioms glue

end TractableCSP.BinaryLimit
