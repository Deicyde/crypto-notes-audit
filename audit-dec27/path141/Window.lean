noncomputable section
namespace Path141
open TractableCSP TractableCSP.PathTest Var

variable {k : ℕ} {Γ : ConstraintLanguage D} [Fintype (Var k)]

def firstVar (hk : 3 ≤ k) : Var k := x 1 (by omega) (by omega)
def baseRow (hk : 3 ≤ k) : Part k := Function.update zeroLeaves (firstVar hk) none
def live (hk : 3 ≤ k) (v : Var k) := assign (baseRow hk) v 0

omit [Fintype (Var k)] in
theorem first_live (hk : 3 ≤ k) : live hk (firstVar hk) = zeroLeaves := by
  funext v
  by_cases h : v = firstVar hk
  · subst v; simp [live,assign,firstVar,zeroLeaves]
  · simp [live,assign,baseRow,h]

theorem live_size (hk : 3 ≤ k) (v : Var k) : (vars (live hk v)).card < k+1 := by
  have orig := card_leaves (k := k)
  rw [← first_live hk,live,vars_assign] at orig
  have fresh : firstVar hk ∉ vars (baseRow hk) := by simp [baseRow]
  rw [Finset.card_insert_of_notMem fresh] at orig
  exact Nat.lt_succ_of_le (card_vars_assign (by omega : (vars (baseRow hk)).card < k) v 0)

variable (hk : 3 ≤ k) (I : Instance Γ (Var k))
  (part : ∀ m y, y ∈ partialSolutions m I ↔ (vars y).card ≤ m ∧ Legal hk y)

include part in
theorem slide_pair (u v w : Var k) (ne : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hole : baseRow hk u = none) (fresh : baseRow hk v = none) (bit : baseRow hk w = some 0)
    (R : D → D → Prop)
    (localRules : ∀ p, Legal hk p → test R (p u) (p v) ∧ test choose (p v) (p w))
    (det : ∀ a x b c, R a b → choose b x → R a c → choose c x → b = c)
    (forced : ∀ b, R 0 b → choose b 0 → b = 0)
    (future : Blocked (k+1) (partialSolutions (k+1) I) (live hk v)) :
    Blocked (k+1) (partialSolutions (k+1) I) (live hk u) := by
  have read (y : Part k) (b : D) (ok : assign y v b ∈ partialSolutions (k+1) I)
      (a x : D) (h₁ : y u = some a) (h₂ : y w = some x) : R a b ∧ choose b x := by
    have rules := localRules _ ((part _ _).mp ok).2
    have atV : assign y v b v = some b := by simp [assign]
    exact ⟨rules.1 _ _ (by simp [assign,ne,h₁]) atV,
      rules.2 _ _ atV (by simp [assign,Ne.symm vw,h₂])⟩
  have here : live hk u u = some 0 := by simp [live,assign]
  have there : live hk u w = some 0 := by simp [live,assign,Ne.symm uw,bit]
  refine Blocked.step (live_size hk u) v (by simp [live,assign,Ne.symm ne,fresh]) 0 ?_ ?_ ?_
  · intro y scope b c hb hc
    have val (i : Var k) (hi : live hk u i = some 0) : ∃ d, y i = some d := by
      apply Option.ne_none_iff_exists'.mp
      rw [← mem_vars,scope,mem_vars,hi]
      decide
    obtain ⟨a,ha⟩ := val _ here
    obtain ⟨x,hx⟩ := val _ there
    have rb := read y b hb a x ha hx
    have rc := read y c hc a x ha hx
    exact det a x b c rb.1 rb.2 rc.1 rc.2
  · intro b hb
    have r := read _ b hb _ _ here there
    exact forced b r.1 r.2
  · have swap : assign (live hk u) v 0 = assign (live hk v) u 0 := by
      funext i
      by_cases eu : i = u
      · subst i; simp [assign,live,ne]
      by_cases ev : i = v
      · subst i; simp [assign,live,Ne.symm ne]
      · simp [assign,live,eu,ev]
    rw [swap]
    exact Blocked.drop (live_size hk v) u (by simp [assign,live,ne,hole]) 0 future

include part in
theorem blocked :
    Blocked (k+1) (partialSolutions (k+1) I) zeroLeaves := by
  have fromState (gap i : ℕ) (lo : 2 ≤ i) (hi : i < k) (eq : k = i+gap+1) :
      Blocked (k+1) (partialSolutions (k+1) I) (live hk (a i lo hi)) := by
    induction gap generalizing i with
    | zero =>
      have ei : i = k-1 := by omega
      subst i
      apply Blocked.absent (live_size hk _).le
      intro mem
      have legal := ((part _ _).mp mem).2
      have neq : k ≠ 1 := by omega
      exact legal.finish 0 0 (by simp [live,assign,baseRow,firstVar,zeroLeaves,neq])
        (by simp [live,assign]) rfl rfl
    | succ m ih =>
      have h : i+1 < k := by omega
      refine slide_pair hk I part (a i lo hi) (a (i+1) (by omega) h)
        (x (i+1) (by omega) (by omega)) (by simp) (by simp) (by simp)
        (by simp [baseRow,firstVar,zeroLeaves]) (by simp [baseRow,firstVar,zeroLeaves])
        (by simp [baseRow,firstVar,zeroLeaves,show i ≠ 0 by omega]) link
        (fun _ ok => ⟨ok.step i lo h,ok.inner (i+1) (by omega) h⟩) next_unique step_force ?_
      exact ih (i+1) (by omega) h (by omega)
  rw [← first_live hk]
  refine slide_pair hk I part (firstVar hk) (a 2 (by omega) (by omega))
    (x 2 (by omega) (by omega)) (by simp [firstVar]) (by simp [firstVar]) (by simp)
    (by simp [baseRow]) (by simp [baseRow,firstVar,zeroLeaves])
    (by simp [baseRow,firstVar,zeroLeaves]) left
    (fun _ ok => ⟨ok.start,ok.inner 2 (by omega) (by omega)⟩) start_unique initial_force ?_
  exact fromState (k-3) 2 (by omega) (by omega) (by omega)

include part in
theorem dropped (d : ℕ) (two : 2 ≤ d) : zeroLeaves ∉ rounds I (k+1) d 1 :=
  first_round I two (blocked hk I part)

#print axioms first_live
#print axioms live_size
#print axioms slide_pair
#print axioms blocked
#print axioms dropped
end Path141
end
