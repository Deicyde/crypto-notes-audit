import Inheritance
import Shared.LinearAlgebra.GrowthTactic
import CircuitBounds.Seeded.Circuits

/-! Add an actual seed and one OR gate to an arbitrary SeededCircuit.
The old output was prescribed by the target function. It now becomes an
ordinary gate, so the projection must explicitly reinstall its value. -/

noncomputable section
namespace CircuitBounds.Toggle

variable {n s : ℕ}

def liftGate (g : Fin s) : Fin (s+2) := ⟨g.val,by omega⟩

def liftNode : Node n s → Node n (s+2)
  | .const b => .const b
  | .input i => .input i
  | .gate g => .gate (liftGate g)

def control (s : ℕ) : Fin (s+2) := ⟨s,by omega⟩

variable (W : SeededCircuit n)

abbrev extended : SeededCircuit n where
  size := W.size + 2
  circuit := {
    type := fun g => if h : g.val < W.size then W.circuit.type ⟨g.val,h⟩ else .or
    arg := fun g i =>
      if h : g.val < W.size then liftNode (W.circuit.arg ⟨g.val,h⟩ i)
      else if g.val = W.size then .const false
      else if i = 0 then .gate (liftGate W.output) else .gate (control W.size)
    acyclic := by
      intro g i a eq
      split at eq
      · rename_i h
        rcases hj : W.circuit.arg ⟨g.val,h⟩ i with b | j | t
        · rw [hj] at eq; contradiction
        · rw [hj] at eq; contradiction
        · rw [hj] at eq
          cases eq
          exact W.circuit.acyclic _ _ _ hj
      · rename_i ge
        split at eq
        · contradiction
        · rename_i ne
          split at eq
          · cases eq
            change W.output.val < g.val
            omega
          · cases eq
            change W.size < g.val
            omega }
  IsSeed := fun g => if h : g.val < W.size then W.IsSeed ⟨g.val,h⟩ else g.val = W.size
  output := ⟨W.size+1,by omega⟩
  output_last := rfl
  output_not_seed := by simp [show ¬ W.size + 1 < W.size by omega]

theorem size : (extended W).size = W.size + 2 := rfl

/-- The projection fixes the old output to H, copies all other old gate
variables, and sets the new seed to c. -/
def back (H : Input n → Bool) (c : Bool) : Projection (extended W).Var W.Var :=
  fun z => if h : z.2.val < W.size then
    if z.2.val = W.output.val then .const (H z.1) else .lit (z.1,⟨z.2.val,h⟩) true
  else .const c

variable (f H : Input n → Bool) (c : Bool)

theorem at_old (y : W.Var → Bool) (α : Input n) (g : Fin W.size) :
    (extended W).value f ((back W H c).values y) α (liftGate g) = W.value H y α g := by
  classical
  have old : liftGate g ≠ (extended W).output := by
    intro e
    have eq : g.val = W.size + 1 := congrArg Fin.val e
    omega
  rw [SeededCircuit.value,ite_eq_right old]
  by_cases out : g = W.output
  · subst g
    simp [Projection.values,back,SeededCircuit.var,SeededCircuit.value,extended,liftGate,
      W.output_not_seed,W.output.isLt]
  · have diff : g.val ≠ W.output.val := fun eq => out (Fin.ext eq)
    simp [Projection.values,back,SeededCircuit.var,SeededCircuit.value,extended,liftGate,g.isLt,diff,out]

theorem at_node (y : W.Var → Bool) (α : Input n) (a : Node n W.size) :
    (liftNode a).value α ((extended W).value f ((back W H c).values y) α) =
      a.value α (W.value H y α) := by
  cases a
  · rfl
  · rfl
  · exact at_old W f H c y α _

theorem at_control (y : W.Var → Bool) (α : Input n) :
    (extended W).value f ((back W H c).values y) α (control W.size) = c := by
  have ne : control W.size ≠ (extended W).output := by
    intro e
    have eq : W.size = W.size + 1 := congrArg Fin.val e
    omega
  rw [SeededCircuit.value,ite_eq_right ne]
  simp [Projection.values,back,SeededCircuit.var,control]

theorem reduce (eq : ∀ α, f α = (H α || c)) :
    (back W H c).Reduces ((extended W).tau f) (W.tau H) := by
  rintro Γ ⟨α,g,rfl⟩
  by_cases h : g.val < W.size
  · obtain ⟨j,rfl⟩ : ∃ j : Fin W.size, g = liftGate j := ⟨⟨g.val,h⟩,Fin.ext rfl⟩
    refine .inr ⟨_,⟨α,j,rfl⟩,fun y ok nonseed => ?_⟩
    have nj : ¬ W.IsSeed j := by
      intro seed
      exact nonseed (by simpa [extended,liftGate,j.isLt] using seed)
    change (extended W).value f ((back W H c).values y) α (liftGate j) =
      ((extended W).circuit.type (liftGate j)).apply
        (((extended W).circuit.arg (liftGate j) 0).value α ((extended W).value f ((back W H c).values y) α))
        (((extended W).circuit.arg (liftGate j) 1).value α ((extended W).value f ((back W H c).values y) α))
    have typ : (extended W).circuit.type (liftGate j) = W.circuit.type j := by
      simp [liftGate,j.isLt]
    have arg (i) : (extended W).circuit.arg (liftGate j) i = liftNode (W.circuit.arg j i) := by
      simp [extended,liftGate,j.isLt]
    rw [at_old,typ,arg,arg,at_node,at_node]
    exact ok nj
  · refine .inl fun y nonseed => ?_
    have top : g = (extended W).output := by
      have notBit : g.val ≠ W.size := by
        intro hg
        exact nonseed (by simp [hg])
      apply Fin.ext
      change g.val = W.size + 1
      have le : g.val < W.size + 2 := g.isLt
      omega
    subst g
    have out : (extended W).value f ((back W H c).values y) α (extended W).output = f α := by
      rw [SeededCircuit.value,ite_eq_left rfl]
    have left : (extended W).circuit.arg (extended W).output 0 = .gate (liftGate W.output) := by
      simp [extended,show ¬ W.size + 1 < W.size by omega]
    have right : (extended W).circuit.arg (extended W).output 1 = .gate (control W.size) := by
      simp [extended,show ¬ W.size + 1 < W.size by omega]
    have typ : (extended W).circuit.type (extended W).output = .or := by simp [show ¬ W.size + 1 < W.size by omega]
    rw [Circuit.CorrectAt,typ,left,right,Node.value,Node.value,out,at_old,at_control]
    simpa [SeededCircuit.value,Op.apply] using eq α

theorem off : (back W f false).Reduces ((extended W).tau f) (W.tau f) :=
  reduce W f f false (by simp)

theorem on : (back W H true).Reduces ((extended W).tau (fun _ => true)) (W.tau H) :=
  reduce W (fun _ => true) H true (by simp)

#print axioms size
#print axioms at_old
#print axioms at_node
#print axioms at_control
#print axioms reduce
#print axioms off
#print axioms on


open Classical in
/-- Fix every seed to false and evaluate in gate order. This witnesses at
least one attainable table even for a circuit with no ordinary inputs. -/
def run (α : Input n) (g : Fin W.size) : Bool :=
  if W.IsSeed g then false else
    let earlier := fun a : Fin W.size => if _lt : a < g then run α a else false
    (W.circuit.type g).apply ((W.circuit.arg g 0).value α earlier) ((W.circuit.arg g 1).value α earlier)
termination_by g.val
decreasing_by exact _lt

def table (α : Input n) : Bool := run W α W.output

def fill (z : W.Var) : Bool := run W z.1 z.2

theorem evaluated (α : Input n) (g : Fin W.size) :
    W.value (table W) (fill W) α g = run W α g := by
  classical
  by_cases endGate : g = W.output
  · simp [SeededCircuit.value,endGate,table]
  by_cases seed : W.IsSeed g
  · simp only [SeededCircuit.value,ite_eq_right endGate,SeededCircuit.var,ite_eq_left seed,fill]
    rw [run,run]
    simp [seed]
  · simp [SeededCircuit.value,endGate,SeededCircuit.var,seed,fill]

theorem realizes : ∀ Γ ∈ W.tau (table W), Γ (fill W) := by
  classical
  rintro _ ⟨α,g,rfl⟩ nonseed
  have arg (i : Fin 2) :
      (W.circuit.arg g i).value α (W.value (table W) (fill W) α) =
      (W.circuit.arg g i).value α (fun a => if _lt : a < g then run W α a else false) := by
    cases h : W.circuit.arg g i with
    | const => rfl
    | input => rfl
    | gate a =>
      rw [Node.value,Node.value,evaluated,dite_eq_left (W.circuit.acyclic _ _ _ h)]
  rw [Circuit.CorrectAt,evaluated,arg,arg]
  exact (run.eq_1 W α g).trans (ite_eq_right nonseed)

#print axioms evaluated
#print axioms realizes


def Possible (f : Input n → Bool) : Prop := ∃ y, ∀ Γ ∈ W.tau f, Γ y

def lower (z : (extended W).Var → Bool) : W.Var → Bool := fun v => z (v.1,liftGate v.2)

def oldTarget (z : (extended W).Var → Bool) (α : Input n) : Bool := lower W z (α,W.output)

theorem restore_value (z : (extended W).Var → Bool) (α : Input n) (g : Fin W.size) :
    (extended W).value f z α (liftGate g) = W.value (oldTarget W z) (lower W z) α g := by
  classical
  have old : liftGate g ≠ (extended W).output := by
    intro e
    have eq : g.val = W.size + 1 := congrArg Fin.val e
    omega
  rw [SeededCircuit.value,ite_eq_right old]
  by_cases out : g = W.output
  · subst g
    simp [oldTarget,lower,SeededCircuit.var,SeededCircuit.value,extended,liftGate,
      W.output_not_seed,W.output.isLt]
  · simp [lower,SeededCircuit.var,SeededCircuit.value,extended,liftGate,g.isLt,out]

theorem recover (z : (extended W).Var → Bool) (ok : ∀ Γ ∈ (extended W).tau f, Γ z) :
    Possible W (oldTarget W z) := by
  refine ⟨lower W z,?_⟩
  rintro _ ⟨α,j,rfl⟩ nonseed
  have clear : ¬ (extended W).IsSeed (liftGate j) := by
    simpa [extended,liftGate,j.isLt] using nonseed
  have eq := ok _ ⟨α,liftGate j,rfl⟩ clear
  have typ : (extended W).circuit.type (liftGate j) = W.circuit.type j := by
    simp [liftGate,j.isLt]
  have arg (i) : (extended W).circuit.arg (liftGate j) i = liftNode (W.circuit.arg j i) := by
    simp [extended,liftGate,j.isLt]
  have node (a : Node n W.size) :
      (liftNode a).value α ((extended W).value f z α) =
      a.value α (W.value (oldTarget W z) (lower W z) α) := by
    cases a
    · rfl
    · rfl
    · exact restore_value W f z α _
  rw [Circuit.CorrectAt,typ,arg,arg,restore_value,node,node] at eq
  exact eq

theorem behavior (z : (extended W).Var → Bool) (ok : ∀ Γ ∈ (extended W).tau f, Γ z) :
    ∃ b : Bool, ∀ α, f α = (oldTarget W z α || b) := by
  refine ⟨(extended W).value f z (fun _ => false) (control W.size),fun α => ?_⟩
  have same : (extended W).value f z α (control W.size) =
      (extended W).value f z (fun _ => false) (control W.size) := by
    have ne : control W.size ≠ (extended W).output := by
      intro e
      have eq : W.size = W.size + 1 := congrArg Fin.val e
      omega
    simp only [SeededCircuit.value,ite_eq_right ne]
    simp [SeededCircuit.var,extended,control]
  have eq := ok _ ⟨α,(extended W).output,rfl⟩ (extended W).output_not_seed
  have left : (extended W).circuit.arg (extended W).output 0 = .gate (liftGate W.output) := by
    simp [extended,show ¬ W.size + 1 < W.size by omega]
  have right : (extended W).circuit.arg (extended W).output 1 = .gate (control W.size) := by
    simp [extended,show ¬ W.size + 1 < W.size by omega]
  have typ : (extended W).circuit.type (extended W).output = .or := by
    simp [show ¬ W.size + 1 < W.size by omega]
  rw [Circuit.CorrectAt,typ,left,right,Node.value,Node.value,restore_value,same] at eq
  simpa only [SeededCircuit.value,ite_eq_left rfl,ite_true,Op.apply] using eq

/-- Exactly one possible new target. No other truth table changes membership. -/
theorem range_iff : Possible (extended W) f ↔ Possible W f ∨ f = (fun _ => true) := by
  constructor
  · rintro ⟨z,ok⟩
    obtain ⟨b,out⟩ := behavior W f z ok
    cases b with
    | false =>
      have eq : f = oldTarget W z := funext fun α => by simpa using out α
      exact .inl (eq.symm ▸ recover W f z ok)
    | true => exact .inr (funext fun α => by simpa using out α)
  · have transfer (h : Input n → Bool) (p : Projection (extended W).Var W.Var)
        (r : p.Reduces ((extended W).tau f) (W.tau h)) (yes : Possible W h) :
        Possible (extended W) f := by
      obtain ⟨y,hg⟩ := yes
      refine ⟨p.values y,fun Γ mem => ?_⟩
      rcases r Γ mem with easy | ⟨δ,hd,imp⟩
      · exact easy y
      · exact imp y (hg δ hd)
    rintro (yes | rfl)
    · exact transfer _ _ (off W f) yes
    · exact transfer _ _ (on W (table W)) ⟨fill W,realizes W⟩

#print axioms restore_value
#print axioms recover
#print axioms behavior
#print axioms range_iff

end CircuitBounds.Toggle

namespace CircuitBounds.Audit
open Filter

variable {n : ℕ}

/-- A table independent of the seeds, satisfying the switched circuit. -/
theorem accepts_true (W : SeededCircuit n) :
    Sat ((Toggle.extended W).tau (fun _ => true)) :=
  sat_of_reduces (Toggle.on W (Toggle.table W)) ⟨Toggle.fill W,Toggle.realizes W⟩

/-- The per-parameter conclusion of Masking.lean, lines 56–58. -/
def Good (U V : SeededCircuit n) (k h : ℕ) : Prop :=
  ∀ f, ∃ μ, Switches μ (V.tau f) (U.tau f) k h

theorem preserved {U W : SeededCircuit n} {k h : ℕ} (good : Good U W k h) :
    Good U (Toggle.extended W) k h := by
  intro f
  obtain ⟨μ,s⟩ := good f
  exact ⟨_,precompose (Toggle.off W f) s⟩

def SwitchingClaim (extra : ∀ {n : ℕ}, SeededCircuit n → Prop) : Prop :=
  ∃ C : ℕ, ∀ {n h k : ℕ} (U : SeededCircuit n), 0 < h → n ≤ h → h ≤ k → k ≤ 21 * h ^ 2 →
    C * (h * k) ^ 5 * U.size ≤ 2 ^ h →
    ∃ V : SeededCircuit n, V.size ≤ C * (h * k) ^ 5 * U.size ∧ Good U V k h ∧ extra V

def Original : Prop :=
  ∃ C : ℕ, ∀ {n h k : ℕ} (U : SeededCircuit n), 0 < h → n ≤ h → h ≤ k → k ≤ 21 * h ^ 2 →
    C * (h * k) ^ 5 * U.size ≤ 2 ^ h →
    ∃ V : SeededCircuit n, V.size ≤ C * (h * k) ^ 5 * U.size ∧
      ∀ f, ∃ μ, Switches μ (V.tau f) (U.tau f) k h

/-- Choosing C+2 absorbs one seed and one output node. The separation does
not use the relaxation of the ceiling from 2^n to 2^h. -/
theorem augmented_iff : Original ↔ SwitchingClaim (fun V => Sat (V.tau fun _ => true)) := by
  constructor
  · rintro ⟨C,original⟩
    refine ⟨C+2,fun {n h k} U hp nh hk kh fits => ?_⟩
    have kp : 0 < k := hp.trans_le hk
    have pos : 0 < (h*k)^5 * U.size := Nat.mul_pos (by positivity) U.size_pos
    have room : C * (h*k)^5 * U.size + 2 ≤ (C+2) * (h*k)^5 * U.size := by
      rw [Nat.add_mul C 2, Nat.add_mul, Nat.mul_assoc 2]
      omega
    obtain ⟨W,small,good⟩ := original U hp nh hk kh (by omega)
    refine ⟨Toggle.extended W,?_,preserved good,accepts_true W⟩
    rw [Toggle.size]
    omega
  · rintro ⟨C,extra⟩
    refine ⟨C,fun {n h k} U hp nh hk kh fits => ?_⟩
    obtain ⟨W,small,good,_⟩ := extra U hp nh hk kh fits
    exact ⟨W,small,good⟩

def zero (n : ℕ) : SeededCircuit n where
  size := 1
  circuit := ⟨fun _ => .or,fun _ _ => .const false,by intros; contradiction⟩
  IsSeed := fun _ => False
  output := ⟨0,by decide⟩
  output_last := rfl
  output_not_seed := id

theorem misses (n : ℕ) : ¬ Sat ((zero n).tau (fun _ => true)) := by
  rintro ⟨y,h⟩
  have eq : true = false := h _ ⟨fun _ => false,(zero n).output,rfl⟩ (fun e => e)
  contradiction

theorem under_paper_cap (base : Original) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      C * (n*n)^5 * (zero n).size ≤ 2 ^ n ∧
      ∃ W : SeededCircuit n, W.size ≤ C * (n*n)^5 * (zero n).size ∧
        Good (zero n) W n n ∧ Sat (W.tau (fun _ => true)) ∧
        ¬ Sat ((zero n).tau (fun _ => true)) := by
  obtain ⟨C,aug⟩ := augmented_iff.mp base
  have grows : ∀ᶠ n : ℕ in atTop, (C+1) * (n*n)^5 ≤ 2 ^ n := by growth
  refine ⟨C+1,by omega,?_⟩
  filter_upwards [grows,eventually_ge_atTop 1] with n fits pos
  have room : C * (n*n)^5 ≤ (C+1) * (n*n)^5 := Nat.mul_le_mul_right _ (by omega)
  have step : n ≤ 21 * n ^ 2 := by nlinarith
  obtain ⟨W,small,good,yes⟩ := aug (zero n) pos le_rfl le_rfl step
    (by simpa [zero] using room.trans fits)
  have sz : (zero n).size = 1 := rfl
  rw [sz,Nat.mul_one] at small ⊢
  exact ⟨fits,W,small.trans room,good,yes,misses n⟩

#print axioms accepts_true
#print axioms preserved
#print axioms augmented_iff
#print axioms misses
#print axioms under_paper_cap

end CircuitBounds.Audit
