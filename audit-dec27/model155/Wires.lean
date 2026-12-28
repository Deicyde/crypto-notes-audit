
namespace Model155
open Nechiporuk Nechiporuk.Storage

variable {d t w : ℕ} (chunk : Fin d ↪ Fin 4 × Fin w) (place : Fin w ↪ Fin 4 × Fin t)

def forward (μ : Word t) (i : Fin d) :=
  ((chunk i).1, left place μ (chunk i).2)

def backward (μ : Word t) (i : Fin d) :=
  ((chunk i).1, right place μ (chunk i).2)

theorem isolated {μ ν : Word t} {i k j : Fin d}
    (a : forward chunk place ν k = forward chunk place μ i)
    (b : backward chunk place ν k = backward chunk place μ j) :
    ν = μ ∧ k = i ∧ j = i := by
  obtain ⟨c,l⟩ := Prod.mk.inj a
  obtain ⟨c',r⟩ := Prod.mk.inj b
  obtain ⟨eq,p,q⟩ := induced place l r
  exact ⟨eq, chunk.injective (Prod.ext c p), chunk.injective (Prod.ext (c'.symm.trans c) q)⟩

/-- The two short addresses are now fixed. At each remaining tag the cell
can be empty or store a whole word. -/
abbrev Slice (d t : ℕ) := Word t → Option (Word d)
def hit (T : Slice d t) (μ : Word t) (y : Word d) (i : Fin d) : Prop :=
  ∃ z, T μ = some z ∧ z i = y i

structure Packet (d t : ℕ) where
  tag : Word t
  bit : Fin d
  port : Fin d
  ok : Bool

variable (T : Slice d t) (μ : Word t) (y : Word d)

/-- Complete transit, including the return guard. Even the failure exit
must test the tag before it can leave its reversed tree. -/
def Via (i : Fin d) (e : Packet d t) : Prop :=
  forward chunk place e.tag e.bit = forward chunk place μ i ∧
  backward chunk place e.tag e.bit = backward chunk place μ e.port ∧
  (e.ok = true ↔ hit T e.tag y e.bit)

theorem route (i : Fin d) (e : Packet d t) :
    Via chunk place T μ y i e ↔
    e.tag = μ ∧ e.bit = i ∧ e.port = i ∧ (e.ok = true ↔ hit T μ y i) := by
  constructor
  · rintro ⟨l,r,b⟩
    obtain ⟨a,c,f⟩ := isolated chunk place l r
    exact ⟨a,c,f, by rwa [a,c] at b⟩
  · rintro ⟨a,c,f,b⟩
    simp only [Via,a,c,f,b,and_self]

theorem one_transit (i : Fin d) : ∃! e, Via chunk place T μ y i e := by
  classical
  let z := decide (hit T μ y i)
  refine ⟨⟨μ,i,i,z⟩,(route ..).mpr ⟨rfl,rfl,rfl,decide_eq_true_iff⟩,?_⟩
  rintro ⟨u,k,j,o⟩ v
  have hv : u = μ ∧ k = i ∧ j = i ∧ (o = true ↔ hit T μ y i) := (route ..).mp v
  obtain ⟨rfl,rfl,rfl,e⟩ := hv
  have h : o = z := Bool.eq_iff_iff.mpr (e.trans decide_eq_true_iff.symm)
  rw [h]

def Step (a b : ℕ) : Prop :=
  ∃ (i : Fin d) (e : Packet d t), a = i.val ∧ Via chunk place T μ y i e ∧
    e.ok = true ∧ b = e.port.val + 1

theorem step_iff (a b : ℕ) :
    Step chunk place T μ y a b ↔ ∃ i : Fin d, a = i.val ∧ hit T μ y i ∧ b = a+1 := by
  constructor
  · rintro ⟨i,e,rfl,v,ok,rfl⟩
    obtain ⟨_,_,eq,h⟩ := (route ..).mp v
    exact ⟨i,rfl,h.mp ok,by rw [eq]⟩
  · rintro ⟨i,rfl,h,rfl⟩
    exact ⟨i,⟨μ,i,i,true⟩,rfl,(route ..).mpr ⟨rfl,rfl,rfl,iff_of_true rfl h⟩,rfl,rfl⟩

theorem increases {a b : ℕ} (path : Relation.TransGen (Step chunk place T μ y) a b) : a < b := by
  induction path with
  | single h => obtain ⟨_,_,_,eq⟩ := (step_iff ..).mp h; omega
  | tail _ h ih => obtain ⟨_,_,_,eq⟩ := (step_iff ..).mp h; omega

theorem reaches (n : ℕ) (hn : n ≤ d) :
    Relation.ReflTransGen (Step chunk place T μ y) 0 n ↔ ∀ i : Fin d, i.val < n → hit T μ y i := by
  constructor
  · intro path
    clear hn
    induction path with
    | refl => intro i hi; omega
    | tail _ h ih =>
      obtain ⟨j,rfl,hj,rfl⟩ := (step_iff ..).mp h
      intro i hi
      obtain lt | eq := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · exact ih i lt
      · rwa [Fin.ext eq]
  · induction n with
    | zero => exact fun _ => .refl
    | succ n ih =>
      intro h
      exact (ih (by omega) fun i hi => h i (by omega)).tail
        ((step_iff ..).mpr ⟨⟨n,hn⟩,rfl,h _ (Nat.lt_succ_self _),rfl⟩)

theorem success (hd : 0 < d) :
    Relation.ReflTransGen (Step chunk place T μ y) 0 d ↔ T μ = some y := by
  rw [reaches _ _ _ _ _ _ le_rfl]
  constructor
  · intro h
    obtain ⟨z,tz,_⟩ := h ⟨0,hd⟩ hd
    rw [tz]
    apply congrArg some
    funext i
    obtain ⟨w,tw,eq⟩ := h i i.isLt
    rwa [Option.some.inj (tz.symm.trans tw)]
  · intro h i _
    exact ⟨y,h,rfl⟩

#print axioms isolated
#print axioms route
#print axioms one_transit
#print axioms step_iff
#print axioms increases
#print axioms reaches
#print axioms success
end Model155
