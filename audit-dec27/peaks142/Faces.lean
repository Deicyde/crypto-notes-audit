import Std

/- Pointwise translations of the finite-set predicates. Only the incidence
   laws matter. They hold for arbitrary predicates on vertices. -/
namespace Incidence142
abbrev Face := Nat → Prop
abbrev Complex := Face → Prop
def inside (A B : Face) := ∀ v, A v → B v
def join (A B : Face) : Face := fun v => A v ∨ B v
def erase (U : Face) (b : Nat) : Face := fun v => v ≠ b ∧ U v
def proper (S U : Face) := inside S U ∧ ¬ inside U S
def down (K : Complex) := ∀ S, K S → ∀ T, inside T S → K T
def sides (A B : Face) := (∃ v, A v) ∧ (∃ v, B v) ∧ ∀ v, A v → ¬ B v
def link (K : Complex) (A B : Face) :=
  ¬ K B ∧ ∀ S, inside A S → (K S ↔ proper S (join A B))
def legal (K : Complex) (A B : Face) :=
  (∀ S, K S → ¬ inside B S ∧ (inside A S → inside S (join A B))) ∧
  ∀ b, B b → K (erase (join A B) b)
def flip (K : Complex) (A B : Face) : Complex := fun S =>
  (K S ∧ ¬ inside A S) ∨ (inside B S ∧ proper S (join A B))

variable {K : Complex} {A B S T : Face}

theorem trans (h : inside A S) (g : inside S T) : inside A T :=
  fun v hv => g v (h v hv)

theorem noBoth (p : proper S (join A B)) (a : inside A S) (b : inside B S) : False :=
  p.2 (fun v h => h.elim (a v) (b v))

theorem agree (dk : down K) (ab : sides A B) : legal K A B ↔ link K A B := by
  classical
  constructor
  · rintro ⟨old, allBut⟩
    refine ⟨fun h => (old B h).1 (fun _ hv => hv), fun S a => ⟨fun hs =>
      ⟨(old S hs).2 a, fun back => (old S hs).1 (fun v hv => back v (.inr hv))⟩, ?_⟩⟩
    intro h
    have miss : ∃ v, B v ∧ ¬ S v := by
      apply Classical.byContradiction
      intro hm
      exact noBoth h a (fun v hv => Classical.byContradiction (fun hvs => hm ⟨v, hv, hvs⟩))
    obtain ⟨b, hb, nb⟩ := miss
    exact dk _ (allBut b hb) S fun v hv => ⟨fun eq => nb (eq ▸ hv), h.1 v hv⟩
  · rintro ⟨nb, mem⟩
    refine ⟨fun S hs => ⟨fun b => nb (dk S hs B b), fun a => ((mem S a).mp hs).1⟩, ?_⟩
    intro b hb
    have a : inside A (erase (join A B) b) :=
      fun v hv => ⟨fun eq => ab.2.2 v hv (eq.symm ▸ hb), .inl hv⟩
    exact (mem _ a).mpr ⟨fun _ h => h.2, fun h => (h b (.inr hb)).1 rfl⟩

theorem closed (dk : down K) (ab : sides A B) (lk : link K A B) : down (flip K A B) := by
  intro S h T t
  rcases h with ⟨hs, na⟩ | ⟨b, p⟩
  · exact .inl ⟨dk S hs T t, fun a => na (trans a t)⟩
  · by_cases bt : inside B T
    · exact .inr ⟨bt, trans t p.1, fun h => p.2 (trans h t)⟩
    · have sub : inside (join A T) (join A B) :=
        fun v hv => hv.elim Or.inl (fun h => p.1 v (t v h))
      have prop : proper (join A T) (join A B) := by
        refine ⟨sub, fun back => ?_⟩
        apply bt
        intro v bv
        rcases back v (.inr bv) with av | tv
        · exact False.elim (ab.2.2 v av bv)
        · exact tv
      have old := (lk.2 _ (fun _ h => Or.inl h)).mpr prop
      exact .inl ⟨dk _ old T (fun _ h => Or.inr h), fun a => noBoth p (trans a t) b⟩

theorem reversedLink (dk : down K) (lk : link K A B) : link (flip K A B) B A := by
  have swap : join B A = join A B := by funext i; exact propext or_comm
  constructor
  · rintro (⟨_, na⟩ | ⟨b, p⟩)
    · exact na (fun _ h => h)
    · exact noBoth p (fun _ h => h) b
  · intro S b
    rw [swap]
    exact ⟨fun h => h.elim (fun old => False.elim (lk.1 (dk S old.1 B b))) And.right,
      fun p => Or.inr ⟨b, p⟩⟩

theorem involution (dk : down K) (lk : link K A B) : flip (flip K A B) B A = K := by
  have swap : join B A = join A B := by funext i; exact propext or_comm
  funext S
  apply propext
  unfold flip
  rw [swap]
  constructor
  · rintro (⟨h, nb⟩ | ⟨a, p⟩)
    · exact h.elim And.left (fun h => False.elim (nb h.1))
    · exact (lk.2 S a).mpr p
  · intro hs
    by_cases a : inside A S
    · exact Or.inr ⟨a, (lk.2 S a).mp hs⟩
    · exact Or.inl ⟨.inl ⟨hs, a⟩, fun b => lk.1 (dk S hs B b)⟩

#print axioms trans
#print axioms noBoth
#print axioms agree
#print axioms closed
#print axioms reversedLink
#print axioms involution
end Incidence142
