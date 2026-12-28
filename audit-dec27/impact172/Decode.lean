import Complete
import CircuitBounds.Seeded

/-! A local certificate for an implementation. All generators are treated as
    black boxes. Nothing about their output law is assumed for this direction. -/
noncomputable section
namespace Impact172
open CircuitBounds CircuitBounds.Masking
variable {n q m : ℕ} {U V : SeededCircuit n}

abbrev Label (U : SeededCircuit n) (q m : ℕ) := Wire (World U q m) n

/-- Physical node numbers at the interface. Only the fields of used ports
    matter. There are no injectivity or independence requirements. -/
structure Ports (U V : SeededCircuit n) (q m : ℕ) where
  stream : Fin q → Site U → Bit q m → Fin V.size
  share : Fin q → Site U → Fin m → Fin V.size
  cell : Fin U.size → Pos m → Fin V.size

variable (L : Ports U V q m)

/-- Read actual values from the physical circuit. -/
def Ports.read (f : Input n → Bool) (z : V.Var → Bool) : Source U q m where
  stream l g t := V.value f z t.1 (L.stream l g t.2)
  part l g b := V.value f z (fun _ => false) (L.share l g b)
  cells a σ := V.value f z (fun _ => false) (L.cell a σ)

/-- Exactly the three kinds of source nodes. Seed-site stream outputs other
    than the separate shared pointer bits do not enter the gate computation. -/
inductive Boundary : Fin V.size → Label U q m → Prop
  | stream (l g j) (ordinary : ¬IsSeedSite U g) :
      Boundary (L.stream l g j) (fun x α => x.key l g (α,j))
  | share (l g b) (site : IsSeedSite U g) (seed : V.IsSeed (L.share l g b)) :
      Boundary (L.share l g b) (fun x _ => x.key l g (fun _ => false,.inl b))
  | cell (a σ) (old : U.IsSeed a) (seed : V.IsSeed (L.cell a σ)) :
      Boundary (L.cell a σ) ((universal U q m).copy a σ)

theorem boundary_value (l₀ : Fin q) (f : Input n → Bool) (z : V.Var → Bool)
    {g : Fin V.size} {w : Label U q m} (h : Boundary L g w) (α : Input n) :
    V.value f z α g = w ((L.read f z).world l₀) α := by
  cases h with
  | stream l g j ordinary =>
    exact (congrFun ((L.read f z).ordinary l₀ l g ordinary) (α,j)).symm
  | share l g b site seed =>
    exact (V.value_seed f seed z α (fun _ => false)).trans
      ((L.read f z).seedShare l₀ l g site _ b).symm
  | cell a σ old seed =>
    exact (V.value_seed f seed z α (fun _ => false)).trans
      ((L.read f z).copy l₀ a old σ α).symm

/-- Gate labels may invoke the same one-premise rule as a source disguise.
    Only gates upstream of the output and downstream of the ports need labels.
    Pins, constants and input copies can have unconditional equations. -/
structure Layout (L : Ports U V q m) where
  active : Fin V.size → Prop
  label : Fin V.size → Label U q m
  last : active V.output
  out : label V.output = fun x α => x.f α
  localGate : ∀ g, active g → Boundary L g (label g) ∨
    (¬V.IsSeed g ∧ (∀ i a, V.circuit.arg g i = .gate a → active a) ∧
      (U.disguise (Key := Keys U q (Full n q m)) (fun _ => True)).Holds
        (fun x α => V.circuit.CorrectAt α (label · x α) g))

def Sat {X : Type} (Γ : Constraints X) := ∃ z, ∀ c ∈ Γ, c z

variable {L}

/-- No hypothesis about the delivered values of edges or the decoding of a
    satisfying assignment. They follow by induction from the local labels. -/
theorem agree (A : Layout L) (l₀ : Fin q) (f : Input n → Bool) (z : V.Var → Bool)
    (sat : ∀ c ∈ V.tau f, c z) (α : Input n) (g : Fin V.size) (hg : A.active g) :
    V.value f z α g = A.label g ((L.read f z).world l₀) α := by
  let x := (L.read f z).world l₀
  have honest : Correct x := (L.read f z).correct l₀
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    rcases A.localGate g hg with port | ⟨gate, parents, holds⟩
    · exact boundary_value _ _ _ _ port _
    have claim : V.circuit.CorrectAt α (A.label · x α) g := by
      rcases holds with always | ⟨_, ⟨a, rfl⟩, use⟩
      · exact always x α
      · exact use x α (honest α a)
    have eq (i : Fin 2) :
        (V.circuit.arg g i).value α (V.value f z α) =
        (V.circuit.arg g i).value α (A.label · x α) := by
      cases h : V.circuit.arg g i with
      | input => rfl
      | const => rfl
      | gate a => exact ih a (V.circuit.acyclic _ _ _ h) (parents i a h)
    have correct := sat _ ⟨α,g,rfl⟩ gate
    rw [Circuit.CorrectAt, eq, eq] at correct
    exact correct.trans claim.symm

theorem decode (A : Layout L) (pos : 0 < q) (f : Input n → Bool) :
    Sat (V.tau f) → Sat (U.tau f) := by
  rintro ⟨z, sat⟩
  let l₀ : Fin q := ⟨0,pos⟩
  let x := (L.read f z).world l₀
  have eq : f = x.f := by
    funext α
    have e := agree A l₀ f z sat α V.output A.last
    rw [A.out, SeededCircuit.value, ite_eq_left rfl] at e
    exact e
  rw [eq]
  refine ⟨x.y, ?_⟩
  rintro _ ⟨α,g,rfl⟩
  exact (L.read f z).correct l₀ α g

theorem sat_of_reduces {X Y : Type} {Φ : Constraints X} {Ψ : Constraints Y}
    (reduces : Φ.ReducesTo Ψ) (hy : Sat Ψ) : Sat Φ := by
  obtain ⟨y, hy⟩ := hy
  obtain ⟨ρ,hρ⟩ := reduces
  refine ⟨ρ.values y, fun c hc => ?_⟩
  rcases hρ c hc with yes | ⟨d,hd,imp⟩
  · exact yes y
  · exact imp y (hy d hd)

theorem exact_range (A : Layout L) (pos : 0 < q)
    (reduces : ∀ f, (V.tau f).ReducesTo (U.tau f)) (f : Input n → Bool) :
    Sat (V.tau f) ↔ Sat (U.tau f) :=
  ⟨decode A pos f, sat_of_reduces (reduces f)⟩

open ProofSystems
variable {W : Type} {Φ : CNF W} {s : ℕ} {f : Input n → Bool}

/-- This also applies to a witness without a layout, and to extra tables. -/
theorem cnf_satisfiable (reduces : (Constraints.ofCNF Φ).ReducesTo (V.tau f))
    (yes : Sat (V.tau f)) : Φ.Satisfiable := by
  obtain ⟨z,hz⟩ := sat_of_reduces reduces yes
  exact ⟨z, fun C hc => hz _ ⟨C,hc,rfl⟩⟩

theorem no_fitted_witness (enc : IsEncoding Φ s f) (unsat : ¬Φ.Satisfiable)
    (fits : V.size ≤ s) : ¬ Sat (V.tau f) :=
  fun yes => unsat (cnf_satisfiable (enc V fits) yes)

end Impact172

#print axioms Impact172.boundary_value
#print axioms Impact172.agree
#print axioms Impact172.decode
#print axioms Impact172.exact_range
#print axioms Impact172.cnf_satisfiable
#print axioms Impact172.no_fitted_witness
