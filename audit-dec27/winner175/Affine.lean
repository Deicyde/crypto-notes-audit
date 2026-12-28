import Pinned

noncomputable section
namespace ParityInterpolation.Dispute
open ProofSystems Classical
variable {D : Dispute} {C L : LinearClause ℕ} {e : LinearEquation ℕ}
variable {a b c : ℕ → Bool} {p i j t r : Bool} {k : ℕ} {u v w : List Bool}

def triple : List Bool → List Bool → List Bool → List Bool
  | x::xs, y::ys, z::zs => (x ^^ y ^^ z) :: triple xs ys zs
  | _, _, _ => []

theorem triple_maps {X : Type} (xs : List X) (l m n : X → Bool) :
    triple (xs.map l) (xs.map m) (xs.map n) = xs.map (fun x => l x ^^ m x ^^ n x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [triple, ih]

theorem triple_cancel (h : u.length = v.length) : triple u u v = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [triple]
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [triple, ih h]

theorem three_parity (h : List ℕ) :
    parity (fun v => a v ^^ b v ^^ c v) h = (parity a h ^^ parity b h ^^ parity c h) := by
  induction h with
  | nil => rfl
  | cons i h ih =>
    simp only [parity,ih]
    have law (x y z f g h : Bool) :
        ((x ^^ y ^^ z) ^^ (f ^^ g ^^ h)) = ((x ^^ f) ^^ (y ^^ g) ^^ (z ^^ h)) := by
      decide +revert
    exact law _ _ _ _ _ _

theorem three_share (e : LinearEquation ℕ) :
    D.share p (fun v => a v ^^ b v ^^ c v) e =
      (D.share p a e ^^ D.share p b e ^^ D.share p c e) := by
  simp only [share, three_parity]
  generalize parity a _ = x
  generalize parity b _ = y
  generalize parity c _ = z
  generalize (!p && !e.2) = s
  cases x <;> cases y <;> cases z <;> cases s <;> decide

theorem Possible.three (a : D.Possible p C u) (b : D.Possible p C v)
    (c : D.Possible p C w) : D.Possible p C (triple u v w) := by
  obtain ⟨x,hx,rfl⟩ := a
  obtain ⟨y,hy,rfl⟩ := b
  obtain ⟨z,hz,rfl⟩ := c
  refine ⟨fun l => x l ^^ y l ^^ z l, fun l hl => ?_, ?_⟩
  · simp [hx l hl,hy l hl,hz l hl]
  rw [triple_maps]
  exact List.map_congr_left fun E _ => three_share E

/-- At one extra coordinate take the requested bit whenever it is available. -/
def pick (D : Dispute) (p : Bool) (e : LinearEquation ℕ) (C : LinearClause ℕ)
    (w : List Bool) (r : Bool) : Bool :=
  if D.Possible p (e::C) (r::w) then r else !r

theorem Possible.pick (h : D.Possible p C w) (e : LinearEquation ℕ) (r : Bool) :
    D.Possible p (e::C) (D.pick p e C w r :: w) := by
  unfold Dispute.pick
  split
  · assumption
  · rename_i no
    obtain ⟨x,hx,rfl⟩ := h
    have ne : D.share p x e ≠ r := fun eq => no ⟨x,hx,by rw [List.map_cons,eq]⟩
    exact ⟨x,hx,by rw [List.map_cons,Bool.eq_not.mpr ne]⟩

/-- A double fiber at one feasible string gives a double fiber everywhere. -/
theorem both (a : D.Possible p (e::C) (i::u)) (b : D.Possible p (e::C) (j::u))
    (ne : i ≠ j) (h : D.Possible p C v) (r : Bool) : D.Possible p (e::C) (r::v) := by
  have len : u.length = v.length := by
    obtain ⟨x,_,hu⟩ := a
    obtain ⟨y,_,hv⟩ := h
    have := congrArg List.length hu
    rw [← hv, List.length_map]
    simp only [List.length_map,List.length_cons,Nat.succ.injEq] at this
    exact this.symm
  have l := h.pick e r
  have alt := a.three b l
  rw [triple, triple_cancel len] at alt
  by_cases eq : D.pick p e C v r = r
  · rwa [eq] at l
  have same : (i ^^ j ^^ D.pick p e C v r) = r := by
    have law (a b x y : Bool) : a ≠ b → x ≠ y → (a ^^ b ^^ x) = y := by decide +revert
    exact law _ _ _ _ ne eq
  rwa [same] at alt

theorem pick_three (a : D.Possible p C u) (b : D.Possible p C v) (c : D.Possible p C w)
    (e : LinearEquation ℕ) (r : Bool) :
    D.pick p e C (triple u v w) r =
      (D.pick p e C u r ^^ D.pick p e C v r ^^ D.pick p e C w r) := by
  apply Classical.byContradiction
  intro ne
  have lhs := (a.three b c).pick e r
  have rhs := (a.pick e r).three (b.pick e r) (c.pick e r)
  rw [triple] at rhs
  have always {s} (h : D.Possible p C s) : D.pick p e C s r = r :=
    ite_eq_left (both lhs rhs ne h r)
  exact ne (by rw [always a,always b,always c,always (a.three b c)]; simp)

theorem answer_three (a : D.Possible p (D.line k) u)
    (b : D.Possible p (D.line k) v) (c : D.Possible p (D.line k) w) (r : Bool) :
    D.answer p k (triple u v w) r =
      (D.answer p k u r ^^ D.answer p k v r ^^ D.answer p k w r) :=
  pick_three a b c (D.question k) r

theorem terminal_uniform (D : Dispute) (k : ℕ) (w v : List Bool) (p : Bool) :
    D.node (k,w,none) = .terminal p ↔ D.node (k,v,none) = .terminal p := by
  simp only [node]
  by_cases h : D.line k ∈ D.A <;> by_cases g : D.line k ∈ D.B <;> simp [h,g]

#print axioms Possible.three
#print axioms both
#print axioms pick_three
#print axioms answer_three
#print axioms terminal_uniform
end ParityInterpolation.Dispute
end
