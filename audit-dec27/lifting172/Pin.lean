import Shared.Probability.Events
import CircuitBounds.Basics.Switches
import CircuitBounds.Seeded.Circuits

noncomputable section
namespace CircuitBounds.Pin172

variable {n : Nat} (V : SeededCircuit n) (p : Fin V.size → Option Bool)

def Legal : Prop := ∀ g b, p g = some b → V.IsSeed g

/-- All rows are relevant, including dummy variables at former seeds. -/
def Pinned (y : V.Var → Bool) : Prop :=
  ∀ g b, p g = some b → ∀ α, y (α,g) = b

def Sat {X : Type} (P : Constraints X) := ∃ y, ∀ Γ ∈ P, Γ y

/-- Hardwire a prescribed subset of seeds without changing the node set. -/
abbrev fixSeeds : SeededCircuit n where
  size := V.size
  circuit := {
    type := fun g => if (p g).isSome then .or else V.circuit.type g
    arg := fun g i => match p g with
      | some b => .const b
      | none => V.circuit.arg g i
    acyclic := by
      intro g i a e
      cases hp : p g with
      | none =>
        rw [hp] at e
        exact V.circuit.acyclic _ _ _ e
      | some b => rw [hp] at e; contradiction }
  IsSeed := fun g => V.IsSeed g ∧ p g = none
  output := V.output
  output_last := V.output_last
  output_not_seed := fun h => V.output_not_seed h.1

theorem size_eq : (fixSeeds V p).size = V.size := rfl

variable {V p} {f : Input n → Bool} {y : V.Var → Bool}

theorem same_value (h : Pinned V p y) (f : Input n → Bool) (α : Input n) :
    (fixSeeds V p).value f y α = V.value f y α := by
  funext g
  change Fin V.size at g
  unfold SeededCircuit.value SeededCircuit.var
  cases hp : p g with
  | none => by_cases gs : V.IsSeed g <;> simp [fixSeeds,hp,gs]
  | some b => simp [fixSeeds,hp, h g b hp]

theorem fixed_values (ok : Legal V p)
    (sol : ∀ Γ ∈ (fixSeeds V p).tau f, Γ y) : Pinned V p y := by
  intro g b eq α
  have seed := ok g b eq
  have ne : g ≠ V.output := fun e => V.output_not_seed (e ▸ seed)
  have h : (fixSeeds V p).constraint f α g y := sol _ ⟨α,g,rfl⟩
  simpa [SeededCircuit.constraint,Circuit.CorrectAt,SeededCircuit.value,SeededCircuit.var,
    fixSeeds,eq,ne] using h

theorem forward (ok : Legal V p) (hp : Pinned V p y) (α : Input n) (g : Fin V.size)
    (h : V.constraint f α g y) : (fixSeeds V p).constraint f α g y := by
  intro ns
  rw [show (fixSeeds V p).circuit.CorrectAt α ((fixSeeds V p).value f y α) g =
    (fixSeeds V p).circuit.CorrectAt α (V.value f y α) g by rw [same_value hp]]
  cases e : p g with
  | none =>
    have hn : ¬ V.IsSeed g := fun seed => ns ⟨seed,e⟩
    simpa [Circuit.CorrectAt,fixSeeds,e] using h hn
  | some b =>
    have val : V.value f y α g = b := by
      by_cases out : g = V.output
      · exact False.elim (V.output_not_seed (out ▸ ok g b e))
      · simp [SeededCircuit.value,out,SeededCircuit.var,hp g b e]
    simp [Circuit.CorrectAt,fixSeeds,e,val]

theorem inverse (ok : Legal V p) (hp : Pinned V p y) (α : Input n) (g : Fin V.size)
    (h : (fixSeeds V p).constraint f α g y) : V.constraint f α g y := by
  intro ns
  have none : p g = none := by
    cases e : p g with
    | none => rfl
    | some b => exact False.elim (ns (ok g b e))
  have k := h (fun seed => ns seed.1)
  rw [same_value hp] at k
  simpa [Circuit.CorrectAt,fixSeeds,none] using k

theorem solutions (ok : Legal V p) (f : Input n → Bool) (y : V.Var → Bool) :
    (∀ Γ ∈ (fixSeeds V p).tau f, Γ y) ↔
      Pinned V p y ∧ (∀ Γ ∈ V.tau f, Γ y) := by
  constructor
  · intro sol
    have hp := fixed_values ok sol
    refine ⟨hp, ?_⟩
    rintro _ ⟨α,g,rfl⟩
    exact inverse ok hp α g (sol _ ⟨α,g,rfl⟩)
  · rintro ⟨hp,sol⟩ _ ⟨α,g,rfl⟩
    exact forward ok hp α g (sol _ ⟨α,g,rfl⟩)

theorem same_projection (ok : Legal V p) {X : Type} {ρ : Projection V.Var X} {Q : Constraints X}
    (pins : ∀ x, Pinned V p (ρ.values x))
    (r : ρ.Reduces (V.tau f) Q) : ρ.Reduces ((fixSeeds V p).tau f) Q := by
  rintro _ ⟨α,g,rfl⟩
  exact (r _ ⟨α,g,rfl⟩).mono fun x hx => forward ok (pins x) α g hx

/-- Edge data for one evaluated masked computation. Only the delivered
    value at the true position is prescribed. Decoys are unrestricted. -/
structure Rows (U : SeededCircuit n) (f : Input n → Bool) (Pos : Type) where
  pointer : Input n → Fin U.size → Pos
  copy : Input n → Fin U.size → Pos → Bool
  arrival : Input n → Fin U.size → Fin 2 → Pos → Bool
  seedPointer : ∀ g, U.IsSeed g → ∀ α β, pointer α g = pointer β g
  seedCopy : ∀ g, U.IsSeed g → ∀ α β, copy α g = copy β g
  route : ∀ α g, ¬U.IsSeed g → ∀ i,
    arrival α g i (pointer α g) =
    (U.circuit.arg g i).value α (fun a => copy α a (pointer α a))
  gate : ∀ α g, ¬U.IsSeed g → ∀ j, copy α g j =
    (U.circuit.type g).apply (arrival α g 0 j) (arrival α g 1 j)
  sink : ∀ α, copy α U.output (pointer α U.output) = f α

variable {U : SeededCircuit n} {Pos : Type}

def Rows.assignment (r : Rows U f Pos) : U.Var → Bool :=
  fun z => r.copy z.1 z.2 (r.pointer z.1 z.2)

theorem Rows.value_at (r : Rows U f Pos) (α : Input n) :
    U.value f r.assignment α = fun g => r.copy α g (r.pointer α g) := by
  funext g
  unfold SeededCircuit.value
  by_cases out : g = U.output
  · subst g
    rw [ite_eq_left rfl,r.sink]
  rw [ite_eq_right out]
  by_cases seed : U.IsSeed g
  · simp only [assignment,SeededCircuit.var,ite_eq_left seed]
    rw [r.seedCopy g seed _ α, r.seedPointer g seed _ α]
  · simp [assignment,SeededCircuit.var,seed]

theorem Rows.decode (r : Rows U f Pos) : Sat (U.tau f) := by
  refine ⟨r.assignment, ?_⟩
  rintro _ ⟨α,g,rfl⟩ ns
  unfold Circuit.CorrectAt
  rw [r.value_at]
  exact (r.gate α g ns _).trans (by rw [r.route α g ns 0,r.route α g ns 1])

theorem exact_target (ok : Legal V p) {ρ : Projection V.Var U.Var}
    (fix : ∀ x, Pinned V p (ρ.values x)) (red : ρ.Reduces (V.tau f) (U.tau f))
    (trace : ∀ y, Pinned V p y → (∀ Γ ∈ V.tau f, Γ y) → Nonempty (Rows U f Pos)) :
    Sat ((fixSeeds V p).tau f) ↔ Sat (U.tau f) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hp,held⟩ := (solutions ok f y).mp hy
    obtain ⟨r⟩ := trace y hp held
    exact r.decode
  · rintro ⟨x,hx⟩
    refine ⟨ρ.values x, fun Γ mem => ?_⟩
    rcases same_projection ok fix red Γ mem with all | ⟨δ,hδ,imp⟩
    · exact all x
    · exact imp x (hx δ hδ)

end CircuitBounds.Pin172

#print axioms CircuitBounds.Pin172.size_eq
#print axioms CircuitBounds.Pin172.same_value
#print axioms CircuitBounds.Pin172.fixed_values
#print axioms CircuitBounds.Pin172.forward
#print axioms CircuitBounds.Pin172.inverse
#print axioms CircuitBounds.Pin172.solutions
#print axioms CircuitBounds.Pin172.same_projection
#print axioms CircuitBounds.Pin172.Rows.value_at
#print axioms CircuitBounds.Pin172.Rows.decode
#print axioms CircuitBounds.Pin172.exact_target

namespace CircuitBounds.Pin172

variable {n : Nat} {U V : SeededCircuit n} {Pos : Type} {p : Fin V.size → Option Bool}

/-- Physical node names, with a single, shared row of seed copies.
    The gate type on each copy of an ordinary node is unchanged. -/
structure Layout (U V : SeededCircuit n) (Pos : Type) where
  copy : Fin U.size → Pos → Fin V.size
  seed : ∀ g, U.IsSeed g → ∀ j, V.IsSeed (copy g j)
  ordinary : ∀ g, ¬U.IsSeed g → ∀ j, ¬V.IsSeed (copy g j) ∧
    V.circuit.type (copy g j) = U.circuit.type g

/-- A certificate for one evaluation of the original unpinned V. Only
    the incoming wires at the designated positions and the sink need tests. -/
structure Delivered (L : Layout U V Pos) (f : Input n → Bool) (y : V.Var → Bool) where
  pointer : Input n → Fin U.size → Pos
  stable : ∀ g, U.IsSeed g → ∀ α β, pointer α g = pointer β g
  route : ∀ α g, ¬U.IsSeed g → ∀ i,
    (V.circuit.arg (L.copy g (pointer α g)) i).value α (V.value f y α) =
      (U.circuit.arg g i).value α (fun a => V.value f y α (L.copy a (pointer α a)))
  sink : ∀ α, V.value f y α (L.copy U.output (pointer α U.output)) = f α

def Delivered.rows {L : Layout U V Pos} {f : Input n → Bool} {y : V.Var → Bool}
    (a : Delivered L f y) (sol : ∀ Γ ∈ V.tau f, Γ y) : Rows U f Pos where
  pointer := a.pointer
  copy := fun α g j => V.value f y α (L.copy g j)
  arrival := fun α g i j => (V.circuit.arg (L.copy g j) i).value α (V.value f y α)
  seedPointer := a.stable
  seedCopy := by
    intro g seed α β
    funext j
    have := L.seed g seed j
    have ne : L.copy g j ≠ V.output := fun e => V.output_not_seed (e ▸ this)
    simp [SeededCircuit.value,SeededCircuit.var,this,ne]
  route := a.route
  gate := by
    intro α g ns j
    obtain ⟨ng,eq⟩ := L.ordinary g ns j
    have h : V.constraint f α (L.copy g j) y := sol _ ⟨α,L.copy g j,rfl⟩
    simpa only [Circuit.CorrectAt,eq] using h ng
  sink := a.sink

theorem restores (ok : Legal V p) (L : Layout U V Pos)
    (delivery : ∀ f y, Pinned V p y → (∀ Γ ∈ V.tau f, Γ y) → Nonempty (Delivered L f y))
    (f : Input n → Bool) : Sat ((fixSeeds V p).tau f) → Sat (U.tau f) := by
  rintro ⟨y,sol⟩
  obtain ⟨hp,held⟩ := (solutions ok f y).mp sol
  obtain ⟨d⟩ := delivery f y hp held
  exact (d.rows held).decode

end CircuitBounds.Pin172

#print axioms CircuitBounds.Pin172.Delivered.rows
#print axioms CircuitBounds.Pin172.restores


namespace CircuitBounds.Tail172

variable {n : Nat} (W : SeededCircuit n)

/-- A gate with both predecessor indices specified. -/
structure Gate (g : Fin W.size) (op : Op) (a b : Fin W.size) : Prop where
  ordinary : ¬ W.IsSeed g
  kind : W.circuit.type g = op
  first : W.circuit.arg g 0 = .gate a
  second : W.circuit.arg g 1 = .gate b

/-- Four gates from the cons case of Builds.function. -/
structure Mux (g test yes no : Fin W.size) where
  neg : Fin W.size
  left : Fin W.size
  right : Fin W.size
  invert : Gate W neg .not test test
  ifYes : Gate W left .and test yes
  ifNo : Gate W right .and neg no
  finish : Gate W g .or left right

/-- The last binary Shannon expansion, followed by the output-copy gate.
    The two lower tests may even use different nodes. -/
structure Suffix where
  leaf : Bool → Bool → Fin W.size
  free : ∀ a b, W.IsSeed (leaf a b)
  inner : Bool → Fin W.size
  test : Bool → Fin W.size
  inside : ∀ a, Mux W (inner a) (test a) (leaf a true) (leaf a false)
  root : Fin W.size
  top : Fin W.size
  outside : Mux W root top (inner true) (inner false)
  out : Gate W W.output .or root root

variable {W} {f : Input n → Bool} {y : W.Var → Bool}

theorem Gate.eval {g a b : Fin W.size} {op : Op} (gate : Gate W g op a b)
    (sol : ∀ Γ ∈ W.tau f, Γ y) (α : Input n) :
    W.value f y α g = op.apply (W.value f y α a) (W.value f y α b) := by
  have h : W.constraint f α g y := sol _ ⟨α,g,rfl⟩
  simpa only [Circuit.CorrectAt,gate.kind,gate.first,gate.second,Node.value] using h gate.ordinary

theorem Mux.eval {g test yes no : Fin W.size} (m : Mux W g test yes no)
    (sol : ∀ Γ ∈ W.tau f, Γ y) (α : Input n) :
    W.value f y α g =
      cond (W.value f y α test) (W.value f y α yes) (W.value f y α no) := by
  rw [m.finish.eval sol, m.ifYes.eval sol, m.ifNo.eval sol, m.invert.eval sol]
  cases W.value f y α test <;> simp

theorem Suffix.eval (s : Suffix W) (sol : ∀ Γ ∈ W.tau f, Γ y) (α : Input n) :
    f α = W.value f y α (s.leaf (W.value f y α s.top)
      (W.value f y α (s.test (W.value f y α s.top)))) := by
  have h := s.out.eval sol α
  rw [Op.apply,Bool.or_self,s.outside.eval sol,(s.inside true).eval sol,(s.inside false).eval sol] at h
  have out : W.value f y α W.output = f α := by simp [SeededCircuit.value]
  rw [out] at h
  refine h.trans ?_
  cases W.value f y α s.top <;> cases W.value f y α (s.test true) <;>
    cases W.value f y α (s.test false) <;> rfl

variable (W) (c : Bool)
-- Uniform version of Fixed.lean evaluation in the earlier switching172 review.
open Classical in
/-- Fix every seed to c and evaluate in gate order. This witnesses at
least one attainable table even for a circuit with no ordinary inputs. -/
def run (α : Input n) (g : Fin W.size) : Bool :=
  if W.IsSeed g then c else
    let earlier := fun a : Fin W.size => if _lt : a < g then run α a else false
    (W.circuit.type g).apply ((W.circuit.arg g 0).value α earlier) ((W.circuit.arg g 1).value α earlier)
termination_by g.val
decreasing_by exact _lt

def table (α : Input n) : Bool := run W c α W.output

def fill (z : W.Var) : Bool := run W c z.1 z.2

theorem evaluated (α : Input n) (g : Fin W.size) :
    W.value (table W c) (fill W c) α g = run W c α g := by
  classical
  by_cases endGate : g = W.output
  · simp [SeededCircuit.value,endGate,table]
  by_cases seed : W.IsSeed g
  · simp only [SeededCircuit.value,ite_eq_right endGate,SeededCircuit.var,ite_eq_left seed,fill]
    rw [run,run]
    simp [seed]
  · simp [SeededCircuit.value,endGate,SeededCircuit.var,seed,fill]

theorem realizes : ∀ Γ ∈ W.tau (table W c), Γ (fill W c) := by
  classical
  rintro _ ⟨α,g,rfl⟩ nonseed
  have arg (i : Fin 2) :
      (W.circuit.arg g i).value α (W.value (table W c) (fill W c) α) =
      (W.circuit.arg g i).value α (fun a => if _lt : a < g then run W c α a else false) := by
    cases h : W.circuit.arg g i with
    | const => rfl
    | input => rfl
    | gate a =>
      rw [Node.value,Node.value,evaluated,dite_eq_left (W.circuit.acyclic _ _ _ h)]
  rw [Circuit.CorrectAt,evaluated,arg,arg]
  exact (run.eq_1 W c α g).trans (ite_eq_right nonseed)

theorem constant_tables (s : Suffix W) :
    ∃ y, ∀ Γ ∈ W.tau (fun _ => c), Γ y := by
  have eq : table W c = fun _ => c := by
    funext α
    rw [s.eval (realizes W c) α, evaluated]
    rw [run]
    exact ite_eq_left (s.free _ _)
  rw [← eq]
  exact ⟨fill W c, realizes W c⟩

end CircuitBounds.Tail172

#print axioms CircuitBounds.Tail172.Gate.eval
#print axioms CircuitBounds.Tail172.Mux.eval
#print axioms CircuitBounds.Tail172.Suffix.eval
#print axioms CircuitBounds.Tail172.evaluated
#print axioms CircuitBounds.Tail172.realizes
#print axioms CircuitBounds.Tail172.constant_tables


namespace CircuitBounds.Pin172

variable {n : Nat} {U V : SeededCircuit n} {Pos : Type} {p : Fin V.size → Option Bool}

/-- A constant missed by the old circuit separates the two ranges. -/
theorem range_gap (ok : Legal V p) (L : Layout U V Pos) (s : Tail172.Suffix V)
    (delivery : ∀ f y, Pinned V p y → (∀ Γ ∈ V.tau f, Γ y) → Nonempty (Delivered L f y))
    (c : Bool) (absent : ¬Sat (U.tau (fun _ => c))) :
    Sat (V.tau (fun _ => c)) ∧ ¬Sat ((fixSeeds V p).tau (fun _ => c)) :=
  ⟨Tail172.constant_tables V c s, fun h => absent (restores ok L delivery _ h)⟩

end CircuitBounds.Pin172

#print axioms CircuitBounds.Pin172.range_gap

-- Native extension
namespace CircuitBounds.Pin172

variable {n k h : Nat} {U V : SeededCircuit n} {Pos : Type}
  {p : Fin V.size → Option Bool} {f : Input n → Bool}

theorem same_law (ok : Legal V p) {μ : Law (Projection V.Var U.Var)}
    (sw : Switches μ (V.tau f) (U.tau f) k h)
    (fix : ∀ ρ ∈ μ.support, ∀ x, Pinned V p (ρ.values x)) :
    Switches μ ((fixSeeds V p).tau f) (U.tau f) k h :=
  ⟨fun ρ hρ => same_projection ok (fix ρ hρ) (sw.reduces ρ hρ), sw.simplifies⟩

theorem repair (ok : Legal V p) (L : Layout U V Pos)
    (delivery : ∀ f y, Pinned V p y → (∀ Γ ∈ V.tau f, Γ y) → Nonempty (Delivered L f y))
    (law : ∀ f, ∃ μ : Law (Projection V.Var U.Var), Switches μ (V.tau f) (U.tau f) k h ∧
      ∀ ρ ∈ μ.support, ∀ x, Pinned V p (ρ.values x)) :
    (fixSeeds V p).size = V.size ∧ ∀ f,
      (Sat ((fixSeeds V p).tau f) ↔ Sat (U.tau f)) ∧
      ∃ μ, Switches μ ((fixSeeds V p).tau f) (U.tau f) k h := by
  refine ⟨rfl, fun target => ?_⟩
  obtain ⟨μ,sw,fixed⟩ := law target
  obtain ⟨ρ,mem⟩ := Finset.nonempty_of_sum_ne_zero (μ.sum_support_mass.trans_ne one_ne_zero)
  refine ⟨exact_target (Pos := Pos) ok (fixed ρ mem) (sw.reduces ρ mem) ?_,
    μ, same_law ok sw fixed⟩
  intro y hp sol
  obtain ⟨d⟩ := delivery target y hp sol
  exact ⟨d.rows sol⟩

end CircuitBounds.Pin172

#print axioms CircuitBounds.Pin172.same_law
#print axioms CircuitBounds.Pin172.repair
