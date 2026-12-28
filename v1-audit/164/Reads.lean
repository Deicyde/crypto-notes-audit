-- The driver inserts the entire WordRAM interpreter and the pinned Layer,
-- run, Program, Program.eval definitions above, using Bool as the bit type.
namespace Reads
open Complexity.WordRAM
variable {w : Nat} (p : Complexity.WordRAM.Program) (n : Nat)

def visible : Option Instr → Bool
  | some (.input _ _) | some (.print _) => true
  | _ => false

def charge : Option Instr → Nat
  | some (.input _ _) => 1
  | _ => 0

def move (c : Config w) : Config w :=
  match p[c.pc]? with
  | some i => i.exec (.replicate n 0) c
  | none => c

inductive First : Config w → Config w → Prop where
  | hit (c) : visible p[c.pc]? = true → First c c
  | later (c d) : visible p[c.pc]? = false → First (move p n c) d → First c d

noncomputable def front (c : Config w) : Config w :=
  letI : Nonempty (Config w) := ⟨p.run w [] [] 0⟩
  Classical.epsilon (First p n c)

theorem at_event (c : Config w) (h : visible p[c.pc]? = true) : front p n c = c := by
  letI : Nonempty (Config w) := ⟨p.run w [] [] 0⟩
  have hex : ∃ d, First p n c d := ⟨c,.hit _ h⟩
  have found : First p n c (front p n c) := Classical.epsilon_spec hex
  generalize front p n c = d at found ⊢
  cases found with
  | hit => rfl
  | later _ _ he _ => rw [h] at he; contradiction

theorem skip (c : Config w) (h : visible p[c.pc]? = false) :
    front p n c = front p n (move p n c) := by
  have eq : First p n c = First p n (move p n c) := by
    funext d
    apply propext
    refine ⟨fun hd => ?_, .later _ _ h⟩
    cases hd with
    | hit _ he => rw [h] at he; contradiction
    | later _ _ _ rest => exact rest
  unfold front
  rw [eq]

variable {n : Nat} [Inhabited ι] (source : Fin n → ι)
def data (x : ι → Bit) := List.ofFn fun i => (x (source i)).toNat
def index (c : Config w) (a : Nat) : ι :=
  if h : (c.reg a).toNat < n then source ⟨_,h⟩ else default

variable {W : Nat} (enc : Config w → Fin W) (dec : Fin W → Config w)
noncomputable def node (c : Config w) := enc (front p n c)

noncomputable def layer : Layer ι (Fin W) where
  query k := match p[(dec k).pc]? with
    | some (.input _ a) => index source (dec k) a
    | _ => default
  next k b := match p[(dec k).pc]? with
    | some (.input d a) =>
      node (n := n) p enc ((dec k).assign d (.ofNat w (if ((dec k).reg a).toNat < n then b.toNat else 0)))
    | _ => k

def label (k : Fin W) : Bit :=
  match p[(dec k).pc]? with
  | some (.print a) => decide (((dec k).reg a).toNat = 1)
  | _ => false

def cost (u : Nat → Config w) : Nat → Nat
  | 0 => 0
  | i+1 => cost u i + charge p[(u i).pc]?

variable (x : ι → Bit) (r : List Nat)
abbrev path (w : Nat) := p.run w (data source x) r

omit [Inhabited ι] in
theorem silent (t : Nat) (h : visible p[(path p source x r w t).pc]? = false) :
    path p source x r w (t+1) = move p n (path p source x r w t) ∧
    (path p source x r w (t+1)).output = (path p source x r w t).output := by
  let c := path p source x r w t
  change visible p[c.pc]? = false at h
  unfold path
  rw [Complexity.WordRAM.Program.run]
  unfold move
  cases e : p[(p.run w (data source x) r t).pc]? with
  | none => exact ⟨rfl,rfl⟩
  | some i =>
    change p[c.pc]? = some i at e
    rw [e] at h
    cases i <;> simp [visible] at h <;> simp [Instr.exec, Config.assign, data]

omit [Inhabited ι] in
theorem prefix_out (t k : Nat) :
    (path p source x r w t).output <+: (path p source x r w (t+k)).output := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    apply ih.trans
    unfold path
    rw [Nat.add_succ, Complexity.WordRAM.Program.run]
    cases p[(p.run w (data source x) r (t+k)).pc]? with
    | none => exact ⟨[],by simp⟩
    | some i => cases i <;> simp [Instr.exec,Config.assign]

theorem ask_step (c : Config w) (d a : Nat) (ask : p[c.pc]? = some (.input d a))
    (named : dec (enc c) = c) :
    (layer p source enc dec).next (enc c) (x ((layer p source enc dec).query (enc c))) =
      node (n := n) p enc ((Instr.input d a).exec (data source x) c) := by
  by_cases h : (c.reg a).toNat < n <;>
    simp [layer,named,ask,h,index,Instr.exec,data,List.getD_eq_getElem?_getD]

theorem keep (R : Nat) (c : Config w) (a : Nat) (pr : p[c.pc]? = some (.print a))
    (named : dec (enc c) = c) :
    run (List.replicate R (layer p source enc dec)) x (enc c) = enc c := by
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [List.replicate_succ, run]
    simpa only [layer,named,pr] using ih

theorem monotone (u : Nat → Config w) (t k : Nat) :
    cost p u t ≤ cost p u (t+k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.add_succ, cost]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem follow (t k R : Nat) (b : Bit)
    (empty : (path p source x r w t).output = [])
    (out : (path p source x r w (t+k)).output = [b.toNat])
    (few : cost p (path p source x r w) (t+k) ≤ cost p (path p source x r w) t + R)
    (cover : ∀ j < t+k, let v := path p source x r w j
      v.output = [] → visible p[v.pc]? = true → dec (enc v) = v) :
    label p dec (run (List.replicate R (layer p source enc dec)) x
      (node (n := n) p enc (path p source x r w t))) = b := by
  induction k generalizing t R with
  | zero => rw [Nat.add_zero,empty] at out; contradiction
  | succ k ih =>
    let c := path p source x r w t
    have time : t + (k+1) = (t+1)+k := by omega
    have add : cost p (path p source x r w) (t+1) =
        cost p (path p source x r w) t + charge p[c.pc]? := rfl
    have next : path p source x r w (t+1) = (match p[c.pc]? with
      | some instr => instr.exec (data source x) c | none => c) := by
      unfold path; rw [Complexity.WordRAM.Program.run]
    rw [time] at cover out few
    cases hv : visible p[c.pc]? with
    | false =>
      obtain ⟨hc,ho⟩ := silent p source x r t hv
      have h := ih (t+1) R (ho.trans empty) out (by omega) cover
      unfold node at h ⊢
      rw [skip p n c hv, ← hc]
      exact h
    | true =>
      have dc : dec (enc c) = c := cover t (by omega) empty hv
      unfold node
      rw [at_event p n c hv]
      cases hi : p[c.pc]? with
      | none => rw [hi] at hv; contradiction
      | some i =>
        rw [hi] at hv next add
        cases i <;> try contradiction
        case input d a =>
          simp only [charge] at add
          have bound := monotone p (path p source x r w) (t+1) k
          cases R with
          | zero => omega
          | succ R =>
            rw [List.replicate_succ, run, ask_step p source enc dec x c d a hi dc]
            rw [← show path p source x r w (t+1) =
              (Instr.input d a).exec (data source x) c from next]
            exact ih (t+1) R (by rw [next]; exact empty) out (by omega) cover
        case print a =>
          rw [keep p source enc dec x R c a hi dc]
          have growing := prefix_out p source x r (w := w) (t+1) k
          rw [out, next] at growing
          change c.output = [] at empty
          simp [Instr.exec,empty] at growing
          cases b <;> simp_all only [Bool.toNat_false,Bool.toNat_true,label,decide_eq_true_eq,
            decide_eq_false_iff_not] <;> grind

/-- One program for all inputs, all lengths of internal computation and both answers.
    The only states that need names on a successful path are those at an
    input or at the first print. Each input instruction costs a single layer. -/
theorem one_program (R : Nat) :
    ∃ P : BranchingTimeSpace.Program ι, P.width = W ∧ P.layers.length = R ∧
      ∀ (y : ι → Bit) (b : Bit) (t : Nat),
      p.Outputs w (data source y) r [b.toNat] t →
      cost p (path p source y r w) t ≤ R →
      (∀ j < t, let v := path p source y r w j
        v.output = [] → visible p[v.pc]? = true → dec (enc v) = v) → P.eval y = b := by
  refine ⟨⟨W, node (n := n) p enc (p.run w [] r 0),
          List.replicate R (layer p source enc dec), label p dec⟩,
          rfl, List.length_replicate, ?_⟩
  intro y b t out few cover
  apply follow p source enc dec y r 0 t R b rfl
  · rw [Nat.zero_add]; exact out.2
  · rw [Nat.zero_add,cost,Nat.zero_add]; exact few
  · rw [Nat.zero_add]; exact cover

#print axioms at_event
#print axioms skip
#print axioms silent
#print axioms prefix_out
#print axioms ask_step
#print axioms keep
#print axioms monotone
#print axioms follow
#print axioms one_program

end Reads
end BranchingTimeSpace
