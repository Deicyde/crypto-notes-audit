import Node

/- Adapted from Note 178, Luks/Main.lean. Node prices, bounds on
codes, the recursion rule and the initial call are unchanged.
The top group hypothesis now enters only when a trial is good. -/
noncomputable section
namespace GraphIsomorphism.Luks
open Complexity Equiv PermGroups Pointwise Audit178

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (L a)] {I : ∀ a, Instance (V a) (Ω a) (L a)} {c : ℕ}
  {d n t query : α → ℕ}

variable {good : α → Prop}

theorem trial_running (schreier : Schreier) {R : ∀ a, Run (Perm (V a)) (Ω a)} (res : Resources O e d n t query)
    (eff : Effective e V Ω L) (size : ∀ a, Fintype.card (Ω a) ≤ n a)
    (model : ∀ a, O a = guarded (good a) (reply (V a) (Ω a) (L a)))
    (fits : ∀ a, d a ≤ t a)
    (top : ∀ a G W f rest, Admitted (R a) G W (f :: rest) →
      good a → Tame c (d a) (n a) (induced G (blocks W f)))
    (leaves : Solves O e (fun a (J : Instance (V a) (Ω a) (L a)) => Admitted (R a) J.group J.window [])
      fun a _ => query a) :
    Running O e L R c d t query := by
  have ⟨hd, two, _, oracle, _⟩ := res
  have pos (a) : 0 < d a := Nat.zero_lt_of_lt (two a)
  have time := res.time.of_le fun a => Nat.pow_le_pow_right (pos a) (lg_mono (size a))
  let Node := With fun a (s : Instance (V a) (Ω a) (L a) × List (Labels (Ω a))) => IsNode (R a) s.1.group s.1.window s.2
  have solutions : PSize (fun p : Node => e p.1.1) fun p => p.1.2.1.solution := by
    obtain ⟨b, hb, le⟩ := Bounded.cosets eff.points
    exact PBound.of_le (hb.pull (fun p : Node => p.1.1) .self) fun p => le _ ⟨_, isCoset_isos p.2.invariant⟩
  have affordable (p : Node) :
      price c (d p.1.1) (query p.1.1 + 1) p.1.2.1 p.1.2.2 ≤ (query p.1.1 + 1) * factor c (d p.1.1) (n p.1.1) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (rate_le (two _) (Nat.pow_pos (pos _)) p.2.scale_le))).trans
      (le_factor schreier (two _) (size _))
  refine ⟨eff, two, time, oracle, Computes.recursion (b := fun a => (query a + 1) * factor c (d a) (n a))
    (small_nodes eff R) solutions ((res.price.add (.const 1)).mul (res.time.pow _)) affordable
    (fun p => Nat.zero_lt_of_lt (lt_price (pos _) p.2.nonempty)) fun O' more nodes => ?_⟩
  refine .branch (fun p => p.1.2.2 = []) (by polytime) ?_ ?_
  · -- With an empty chain, the window lies within a row.
    have leaf := leaves.call (fun p : {p : Node // p.1.2.2 = []} => p.1.1.1) (fun p => p.1.1.2.1)
      (e' := sub (sub (ext e _) _) _) PTree.self.fst (by polytime) fun p => by
        have h := p.1.2.toAdmitted
        rwa [p.2] at h
    exact (leaf.extend fun _ => more _).mono fun p => Nat.le_sub_one_of_lt (lt_price (pos _) p.1.2.nonempty)
  · have run : Running O' e L R c d t query := ⟨eff, two, time, oracle.extend more, nodes⟩
    have extend (a) : (O' a).Extends (guarded (good a) (reply (V a) (Ω a) (L a))) := by
      rw [← model a]
      exact more a
    exact Running.guarded_node (good := fun p : {p : Node // ¬p.1.2.2 = []} => good p.1.1.1)
      (run.pull (fun p : {p : Node // ¬p.1.2.2 = []} => p.1.1.1) (by input)) schreier
      (I := fun p => p.1.1.2.1) (chain := fun p => p.1.1.2.2) (by polytime) (by polytime) (by polytime)
      (fun p => p.1.2) (fun p => p.2) (fun _ => extend _) (fun _ => fits _)
      fun _ _ _ h hg => (top _ _ _ _ _ h hg).mono le_rfl le_rfl (pos _) (size _)

theorem trial_rows (schreier : Schreier) {Y : α → Type} [∀ a, MulAction (Perm (V a)) (Y a)] {D : ∀ a, Finset (Y a)}
    {row : ∀ a, Labels (Ω a)} (res : Resources O e d n t query) (hΩ : Listed e Ω) (act : PAct e V Ω) (hI : PTime e I)
    (hrow : PTime e row) (size : ∀ a, Fintype.card (Ω a) ≤ n a) (inv : ∀ a, Invariant (I a).group (I a).window)
    (invD : ∀ a, Invariant (I a).group (D a)) (respects : ∀ a, Respects (I a).group (I a).window (row a))
    (still : ∀ a, ∀ g ∈ fixing (I a).group (D a), ∀ p ∈ (I a).window, row a (g • p) = row a p)
    (tame : ∀ a, good a → Tame c (d a) (n a) (induced (I a).group (D a)))
    (model : ∀ a, O a = guarded (good a) (reply (V a) (Ω a) (Finset (Ω a))))
    (fits : ∀ a, d a ≤ t a)
    (leaves : Solves O e (fun a (J : Instance (V a) (Ω a) (Finset (Ω a))) =>
      Admitted ⟨(I a).group, (I a).window, row a, fixingSubgroup _ (D a : Set (Y a))⟩ J.group J.window [])
      fun a _ => query a) :
    Computes O e (fun a => (query a + 1) * factor c (d a) (n a)) fun a => (I a).solution := by
  let R (a) : Run (Perm (V a)) (Ω a) := ⟨(I a).group, (I a).window, row a, fixingSubgroup _ (D a : Set (Y a))⟩
  have hV : Listed e V := PTime.points (C := fun a => ((I a).group : Set (Perm (V a)))) (PTree.fst hI)
  -- The groups on the blocks are sections of the group on `D`.
  have run : Running O e (fun a => Finset (Ω a)) R c d t query := by
    refine trial_running (good := good) schreier res ⟨hV, hΩ, act, .finset hΩ⟩ size model fits (fun a G W f _ h hg => ?_) leaves
    have s : IsSection (induced G (blocks W f)) (induced (I a).group (D a)) :=
      isSection_induced_induced h.cut.le (invD a) fun _ hg => (mem_fixing.1 (h.still_mem_kernel hg.1 hg.2)).2
    exact s.tame (tame a hg)
  have start (a) : Admitted (R a) (I a).group (I a).window [row a] :=
    .start (R := R a) (inv a) (respects a) fun g hg h => still a g ⟨hg, h⟩
  have solved := run.orbits (I := fun a => (I a).rename) (by polytime) (hrow.cons .nil) start fun a =>
    rateAtMost_of_scale (res.two a) (run.pos a (c + 8)) fun p hp =>
      ((start a).mono .refl ((inv a).orb_subset hp) invariant_orb).scale_le
  exact (solved.mono fun a => le_factor schreier (res.two a) (size a)).congr fun a => solution_rename _

theorem trial_strings (schreier : Schreier) (res : Resources O e d n t query) (hΩ : Listed e Ω) (act : PAct e V Ω)
    (hI : PTime e I) (size : ∀ a, Fintype.card (Ω a) ≤ n a) (inv : ∀ a, Invariant (I a).group (I a).window)
    (tame : ∀ a, good a → Tame c (d a) (n a) (I a).group)
    (model : ∀ a, O a = guarded (good a) (reply (V a) (Ω a) (Finset (Ω a))))
    (fits : ∀ a, d a ≤ t a) :
    Computes O e (fun a => (query a + 1) * factor c (d a) (n a)) fun a => (I a).solution := by
  refine trial_rows (good := good) schreier (D := fun a => (I a).window) (row := fun _ p => {p}) res hΩ act hI (by polytime) size
    inv inv (fun _ _ _ _ _ _ _ eq => by rw [Finset.singleton_inj.1 eq])
    (fun _ _ hg p hp => by rw [(mem_fixing.1 hg).2 p hp]) (fun a hg => (isSection_induced ..).tame (tame a hg))
    model fits (PTime.computes (ptime_solution_of_fixed ?_ ?_))
  · polytime
  · -- A row is a single point, so it only remains to compare two letters.
    exact fun p g hg q hq => Finset.singleton_inj.1 (p.2.rows _ (p.2.invariant g hg q hq) q hq nofun)

#print axioms trial_running
#print axioms trial_rows
#print axioms trial_strings
end GraphIsomorphism.Luks
