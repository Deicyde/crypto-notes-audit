import Std

/- A site has a deterministic majority bit on each input, local to the
   connected component of the site's gate supports. At readout we ask
   for three or four functions of each independent pair. -/
namespace Channel139

inductive Kind | left | right | both | parity deriving DecidableEq
open Kind

abbrev Input := Nat → Bool × Bool
def value (k : Kind) (x : Bool × Bool) : Bool :=
  match k with
  | left => x.1
  | right => x.2
  | both => x.1 && x.2
  | parity => x.1 ^^ x.2

def coord (x : Input) (i : Nat) (b : Bool) : Bool :=
  if b then (x i).2 else (x i).1

def one (i : Nat) (v : Bool × Bool) : Input := fun j => if j = i then v else (false,false)

theorem identify (k l : Kind) (h : ∀ v, value k v = value l v) : k = l := by
  have a := h (true,false)
  have b := h (false,true)
  have c := h (true,true)
  cases k <;> cases l <;> simp [value] at *

theorem varies (k : Kind) : ∃ v, value k v ≠ value k (false,false) := by
  cases k
  · exact ⟨(true,false), by decide⟩
  · exact ⟨(false,true), by decide⟩
  · exact ⟨(true,true), by decide⟩
  · exact ⟨(true,false), by decide⟩

/-- Pick an essential bit. Parity has both. -/
theorem flips (k : Kind) (b : Bool) (ok : (k = left → b = false) ∧ (k = right → b = true)) :
    ∃ u v, value k u ≠ value k v ∧ ∀ c, c ≠ b → coord (fun _ => u) 0 c = coord (fun _ => v) 0 c := by
  cases k <;> cases b <;> simp at ok
  · exact ⟨(false,false), (true,false), by decide⟩
  · exact ⟨(false,false), (false,true), by decide⟩
  · exact ⟨(false,true), (true,true), by decide⟩
  · exact ⟨(true,false), (true,true), by decide⟩
  · exact ⟨(false,false), (true,false), by decide⟩
  · exact ⟨(false,false), (false,true), by decide⟩

/-- The fourth output is optional. -/
def active (extra : Bool) (k : Kind) : Prop := k ≠ parity ∨ extra = true

/-- Only pairs with index less than t are part of the input. -/
structure Model (S C : Type) (t : Nat) (extra : Bool) where
  comp : S → C
  input : Nat → Bool → S
  out : Nat × Kind → S
  answer : S → Input → Bool
  locality : ∀ s x y, (∀ i, i < t → ∀ b, comp (input i b) = comp s →
    coord x i b = coord y i b) → answer s x = answer s y
  correct : ∀ i, i < t → ∀ k, active extra k → ∀ x, answer (out (i,k)) x = value k (x i)

variable {S C : Type} {t : Nat} {extra : Bool} (M : Model S C t extra)

theorem distinct (p q : Nat × Kind) (hp : p.1 < t ∧ active extra p.2) (hq : q.1 < t ∧ active extra q.2)
    (same : M.out p = M.out q) : p = q := by
  obtain ⟨i,k⟩ := p
  obtain ⟨j,l⟩ := q
  have h (x : Input) : value k (x i) = value l (x j) := by
    rw [← M.correct i hp.1 _ hp.2, ← M.correct j hq.1 _ hq.2, same]
  have eq : i = j := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨v, hv⟩ := varies k
    apply hv
    have hx := h (one i v)
    have hy := h (fun _ => (false,false))
    simp only [one, ite_eq_right (Ne.symm ne)] at hx
    exact hx.trans hy.symm
  subst j
  exact congrArg (i, ·) (identify k l fun v => h (fun _ => v))

theorem linked (i : Nat) (hi : i < t) (k : Kind) (hk : active extra k) (b : Bool)
    (ok : (k = left → b = false) ∧ (k = right → b = true)) :
    M.comp (M.input i b) = M.comp (M.out (i,k)) := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,v,hd,keep⟩ := flips k b ok
  apply hd
  have h := M.locality (M.out (i,k)) (one i u) (one i v) (by
    intro j _ c he
    by_cases e : j = i
    · subst j
      have cn : c ≠ b := fun ce => ne (ce ▸ he)
      simpa [coord, one] using keep c cn
    · simp [coord, one, e])
  simpa [M.correct i hi k hk, one] using h

theorem together (i : Nat) (hi : i < t) (k : Kind) (hk : active extra k) :
    M.comp (M.out (i,k)) = M.comp (M.out (i,both)) := by
  by_cases h : k = right
  · subst k
    exact (linked M i hi right hk true (by simp)).symm.trans (linked M i hi both (by simp [active]) true (by simp))
  · exact (linked M i hi k hk false (by simp [h])).symm.trans (linked M i hi both (by simp [active]) false (by simp))

def width (extra : Bool) : Nat := if extra then 4 else 3

def batch (extra : Bool) (i : Nat) : List (Nat × Kind) :=
  if extra then [(i,left),(i,right),(i,both),(i,parity)] else [(i,left),(i,right),(i,both)]

def names (extra : Bool) (is : List Nat) := is.flatMap (batch extra)

theorem mem_names (e : Bool) (is : List Nat) (p : Nat × Kind) :
    p ∈ names e is ↔ p.1 ∈ is ∧ active e p.2 := by
  obtain ⟨i,k⟩ := p
  cases e <;> cases k <;> simp [names, batch, active]

theorem count_names (e : Bool) (is : List Nat) : (names e is).length = width e * is.length := by
  induction is with
  | nil => simp [names]
  | cons i is ih =>
    have hi : (batch e i).length = width e := by cases e <;> rfl
    change (batch e i ++ names e is).length = _
    rw [List.length_append, hi, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem nodup_names (e : Bool) (is : List Nat) (h : is.Nodup) : (names e is).Nodup := by
  induction is with
  | nil => simp [names]
  | cons i is ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    change (batch e i ++ names e is).Nodup
    refine List.nodup_append.mpr ⟨by cases e <;> simp [batch], ih nd, ?_⟩
    intro a ha b hb eq
    subst b
    have ai : a.1 = i := by
      have inOne : a ∈ names e [i] := by simpa [names] using ha
      simpa using ((mem_names e _ a).mp inOne).1
    exact ne (ai ▸ ((mem_names e is a).mp hb).1)

/-- A component traversal starts with a root. Each subsequent edge
    contributes the list of its newly encountered sites. -/
structure Block (k : Nat) (M : Model S C t extra) where
  root : S
  fresh : List (List S)
  few : ∀ e ∈ fresh, e.length + 1 ≤ k
  covers : ∀ s, M.comp s = M.comp root → s ∈ root :: fresh.flatten
  groups : List Nat
  nodup : groups.Nodup
  inside : ∀ i ∈ groups, i < t ∧ M.comp (M.out (i,both)) = M.comp root

variable {k : Nat}

theorem growth (xs : List (List S)) (h : ∀ e ∈ xs, e.length + 1 ≤ k) :
    xs.flatten.length ≤ (k-1)*xs.length := by
  induction xs with
  | nil => simp
  | cons e es ih =>
    have a := h e (by simp)
    have b := ih fun x hx => h x (by simp [hx])
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

theorem capacity (B : Block k M) : width extra * B.groups.length ≤ 1 + (k-1) * B.fresh.length := by
  have nd : ((names extra B.groups).map M.out).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (nodup_names extra B.groups B.nodup)
    intro p q hp hq ne e
    obtain ⟨pIn,pAct⟩ := (mem_names _ _ p).mp hp
    obtain ⟨qIn,qAct⟩ := (mem_names _ _ q).mp hq
    exact ne (distinct M p q ⟨(B.inside _ pIn).1,pAct⟩ ⟨(B.inside _ qIn).1,qAct⟩ e)
  have sub : (names extra B.groups).map M.out ⊆ B.root :: B.fresh.flatten := by
    intro s hs
    obtain ⟨⟨i,a⟩,hp,rfl⟩ := List.mem_map.mp hs
    obtain ⟨mem,act⟩ := (mem_names _ _ _).mp hp
    obtain ⟨hi,h⟩ := B.inside i mem
    exact B.covers _ ((together M i hi a act).trans h)
  have le := nd.length_le_of_subset sub
  rw [List.length_map, count_names, List.length_cons] at le
  have g := growth B.fresh B.few
  omega

def price (extra : Bool) (k : Nat) : Nat :=
  if extra then 5-k else if k = 2 then 2 else 1

theorem charge (hk : 2 ≤ k ∧ k ≤ 4) (B : Block k M) :
    (price extra k) * B.groups.length ≤ B.fresh.length := by
  have h := capacity M B
  have e : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  cases extra <;> rcases e with rfl | rfl | rfl <;> simp [price, width] at h ⊢ <;> omega

theorem lower (hk : 2 ≤ k ∧ k ≤ 4) (bs : List (Block k M)) (s : Nat)
    (allGroups : (bs.map (fun B => B.groups.length)).sum = t)
    (budget : (bs.map (fun B => B.fresh.length)).sum ≤ s) : (price extra k)*t ≤ s := by
  have h : (price extra k)*(bs.map (fun B => B.groups.length)).sum ≤
      (bs.map (fun B => B.fresh.length)).sum := by
    clear allGroups budget
    induction bs with
    | nil => simp
    | cons B bs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (charge M hk B) ih
  rw [allGroups] at h
  exact Nat.le_trans h budget

/-- q quantum reads and r distinct classical controls for a two-wire channel. -/
theorem controlled (q r : Nat) (h : q+r ≤ 2) :
    4 * 2^q = 2^(q+2) ∧ r + (2 + (q+2)) ≤ 6 := by
  rw [Nat.pow_add]
  exact ⟨Nat.mul_comm _ _, by omega⟩

/-- The two input slots per gate plus one final output slot fit in 3s
    even if each slot selects a different direct input. -/
theorem compression (s : Nat) (h : 1 ≤ s) : 2*s + 1 ≤ 3*s := by omega

#print axioms controlled
#print axioms compression
#print axioms identify
#print axioms varies
#print axioms flips
#print axioms distinct
#print axioms linked
#print axioms together
#print axioms nodup_names
#print axioms count_names
#print axioms growth
#print axioms capacity
#print axioms charge
#print axioms lower

end Channel139
