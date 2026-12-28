/- Appended to the upstream definitions by chordal.py. -/
namespace Short

variable (a : ℕ → V) (g : ℕ)

def query : ℕ → List (V × Bool)
  | 0 => []
  | i+1 => (a i, false) :: (a (i+1), true) :: query i

@[simp] theorem query_length (i : ℕ) : (query a i).length = 2*i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [query, ih, Nat.mul_add]

def here (i n : ℕ) : V → ℤ :=
  if n = 2*i then 0 else if n = 2*i+1 then -Pi.single (a (i+1)) 1
  else Pi.single (a i) 1 - Pi.single (a (i+1)) 1

def inside (i n : ℕ) : Prop := 2*i ≤ n ∧ n ≤ 2*i+2

def steps (s : ℕ) (x : V → ℤ) (t : ℕ) : Prop :=
  (s = t ∧ x = 0) ∨ ∃ i < g, inside i s ∧ inside i t ∧ x = here a i t - here a i s

def link (p : Point V) (x : V → ℤ) (q : Point V) := steps a g p.1.length x q.1.length

theorem reverse {s x t} (h : steps a g s x t) : steps a g t (-x) s := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, hi, hp, hq, rfl⟩
  · exact .inl ⟨rfl, neg_zero⟩
  · exact .inr ⟨i, hi, hq, hp, neg_sub _ _⟩

variable {a g}
theorem across {s t i : ℕ} (ne : a i ≠ a (i+1)) (hp : inside i s) (hq : inside i t)
    (diff : s ≠ t) :
    (t = 2*i+2 → (here a i t - here a i s) (a i) ≠ 0) ∧
    (s = 2*i → (here a i t - here a i s) (a (i+1)) ≠ 0) := by
  unfold inside at *
  constructor
  · rintro rfl
    rcases show s = 2*i ∨ s = 2*i+1 by omega with rfl | rfl <;> simp [here, ne, Ne.symm ne]
  · rintro rfl
    rcases show t = 2*i+1 ∨ t = 2*i+2 by omega with rfl | rfl <;> simp [here, ne, Ne.symm ne]

structure Pattern (Γ : SimpleGraph V) (a : ℕ → V) (g : ℕ) : Prop where
  apart (i : ℕ) : i < g → a i ≠ a (i+1)
  gap (i : ℕ) : i+1 < g → a i ≠ a (i+2) ∧ ¬Γ.Adj (a i) (a (i+2))

theorem forward {s t u x y} {C : Finset V} (pat : Pattern Γ a g)
    (hc : Γ.IsClique C) (hx : Supported C x) (hy : Supported C y)
    (first : steps a g s x t) (last : steps a g t y u) (ord : s ≤ u) :
    steps a g s (x+y) u := by
  rcases first with ⟨rfl, rfl⟩ | ⟨i, hi, hs, ht, rfl⟩
  · simpa using last
  rcases last with ⟨rfl, rfl⟩ | ⟨j, hj, ht', hu, rfl⟩
  · exact .inr ⟨i, hi, hs, ht, add_zero _⟩
  by_cases st : s = t
  · subst s
    exact .inr ⟨j, hj, ht', hu, by simp⟩
  by_cases tu : t = u
  · subst u
    exact .inr ⟨i, hi, hs, ht, by simp⟩
  by_cases ij : i = j
  · subst j
    exact .inr ⟨i, hi, hs, hu, by abel⟩
  obtain ⟨eq, mid⟩ : j = i+1 ∧ t = 2*i+2 := by unfold inside at *; omega
  subst j
  have left := (across (pat.apart _ hi) hs ht st).1 mid
  have right := (across (pat.apart _ hj) ht' hu tu).2 (by omega)
  exact ((pat.gap i hj).2 (hc (by_contra fun out => left (hx _ out))
    (by_contra fun out => right (hy _ out)) (pat.gap i hj).1)).elim

theorem saturated (pat : Pattern Γ a g) : IsSaturated Γ (link a g) where
  symm := reverse _ _
  trans {C p x q y r} hc hx hy h k := by
    rcases le_total p.1.length r.1.length with l | l
    · exact forward pat hc hx hy h k l
    have back := forward pat hc (x := -y) (y := -x)
      (fun v hv => by simp [hy v hv]) (fun v hv => by simp [hx v hv])
      (reverse _ _ k) (reverse _ _ h) l
    simpa [link] using reverse _ _ back

theorem spells (a : ℕ → V) (i : ℕ) (bound : i ≤ g) :
    Contains (link a g) (spell 0 (query a i)) := by
  induction i with
  | zero => exact nofun
  | succ i ih =>
    simp only [query, spell, Contains, List.forall_mem_cons]
    refine ⟨?_, ?_, ih (by omega)⟩ <;>
      simp only [link, List.length_cons, query_length] <;>
      refine .inr ⟨i, bound, by unfold inside; omega, by unfold inside; omega, ?_⟩
    · have neg : (Pi.single (a i) (-1) : V → ℤ) = -Pi.single (a i) 1 := by
        ext v
        by_cases h : v = a i
        · subst v
          simp
        · simp [h]
      simp only [here, vector, Bool.cond_false, neg, if_pos (rfl : 2*i+1 = 2*i+1),
        if_neg (show 2*i+1 ≠ 2*i by omega), if_neg (show 2*i+1+1 ≠ 2*i by omega),
        if_neg (show 2*i+1+1 ≠ 2*i+1 by omega)]
      ext v
      simp only [if_true, Pi.neg_apply, Pi.sub_apply]
      omega
    · simp [here, vector]

theorem missed (pat : Pattern Γ a g) (long : 2 ≤ g) :
    ¬Identifies Γ (spell 0 (query a g) ++ subdivide []) ([], 0) (query a g, 0) := by
  intro h
  have h' : steps a g 0 0 (query a g).length :=
    h (link a g) (saturated pat) (fun _ => .inl ⟨rfl,rfl⟩) (by simpa [subdivide] using spells a g le_rfl)
  rw [query_length] at h'
  rcases h' with ⟨h0,_⟩ | ⟨i, _, h1, h2, _⟩
  · omega
  · unfold inside at *; omega

open PresentedGroup (of)
theorem telescope (edges : ∀ i < g, Γ.Adj (a i) (a (i+1))) :
    FreeGroup.evalWord of (query a g) = (of (a g) : ArtinGroup Γ) * (of (a 0))⁻¹ := by
  induction g with
  | zero => simp [query, FreeGroup.evalWord]
  | succ i ih =>
    change (of (a i) : ArtinGroup Γ)⁻¹ * (of (a (i+1)) * FreeGroup.evalWord of (query a i)) = _
    rw [ih (fun j jlt => edges j (by omega)), ← mul_assoc, (ArtinGroup.commute (edges i (by omega))).inv_left.eq]
    simp [mul_assoc]

theorem false_negative (pat : Pattern Γ a g) (long : 2 ≤ g)
    (edges : ∀ i < g, Γ.Adj (a i) (a (i+1))) (closed : a g = a 0) :
    (query a g).length = 2*g ∧ FreeGroup.evalWord of (query a g) = (1 : ArtinGroup Γ) ∧
    ¬Identifies Γ (spell 0 (query a g) ++ subdivide []) ([], 0) (query a g, 0) := by
  exact ⟨query_length _ _, by rw [telescope edges, closed, mul_inv_cancel], missed pat long⟩

end Short
end
open Short
#print axioms query_length
#print axioms reverse
#print axioms across
#print axioms forward
#print axioms saturated
#print axioms spells
#print axioms missed
#print axioms telescope
#print axioms false_negative
end Chordal
end SubgroupMembership
