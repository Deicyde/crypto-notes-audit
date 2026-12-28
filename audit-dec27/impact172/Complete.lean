import CircuitBounds.Masking.Wires

/-! Complete an arbitrary collection of physical source values to a
    single situation in the unrestricted version of the masked layer. -/
noncomputable section
namespace Impact172
open CircuitBounds CircuitBounds.Masking
variable {n q m : ℕ} {U : SeededCircuit n}

abbrev Full (n q m : ℕ) := Input n × Bit q m → Bool
abbrev World (U : SeededCircuit n) (q m : ℕ) := Situation U (Keys U q (Full n q m))
def universal (U : SeededCircuit n) (q m : ℕ) : Layer U q m (Full n q m) :=
  ⟨fun j t α => t (α,j)⟩

def IsSeedSite (U : SeededCircuit n) (g : Site U) : Prop :=
  ∃ a, U.IsSeed a ∧ g = a.castSucc

/-- Raw values at the interface between the generators and the deterministic
    part. Keys at ordinary sites are completely arbitrary functions of the
    row. Seed shares and seed copies are shared across all rows. -/
structure Source (U : SeededCircuit n) (q m : ℕ) where
  stream : Strings U q m
  part : Fin q → Site U → Pos m
  cells : Fin U.size → Pos m → Bool

variable (S : Source U q m)

def Source.pos (a : Fin U.size) : Pos m := ∑ l, S.part l a.castSucc
def Source.oldSeed (a : Fin U.size) := S.cells a (S.pos a)

open Classical in
/-- At each seed site, one noise row supplies the entire off-pointer vector.
    These are auxiliary mathematical values. They are never wired into the
    physical circuit at seed sites. -/
def Source.keys (l₀ : Fin q) : Strings U q m := fun l g p =>
  if h : IsSeedSite U g then
    match p.2 with
    | .inl b => S.part l g b
    | .inr (_, _, δ) => if l = l₀ then S.cells h.choose (δ + S.pos h.choose) else false
  else S.stream l g p

theorem Source.ordinary (l₀ l : Fin q) (g : Site U) (h : ¬IsSeedSite U g) :
    S.keys l₀ l g = S.stream l g := by
  funext p
  simp only [keys, dite_eq_right h]

theorem Source.seedShare (l₀ l : Fin q) (g : Site U) (h : IsSeedSite U g)
    (α : Input n) (b : Fin m) : S.keys l₀ l g (α,.inl b) = S.part l g b := by
  simp only [keys, dite_eq_left h]

theorem Source.pointer (l₀ : Fin q) (a : Fin U.size) (h : U.IsSeed a)
    (α : Input n) : (S.keys l₀).pointer α a.castSucc = S.pos a := by
  unfold Strings.pointer pos
  refine Finset.sum_congr rfl fun l _ => ?_
  funext b
  exact S.seedShare l₀ l a.castSucc ⟨a,h,rfl⟩ α b

theorem Source.seedDecoy (l₀ : Fin q) (a : Fin U.size) (h : U.IsSeed a)
    (α : Input n) (δ : Pos m) :
    (S.keys l₀).decoys α a δ = S.cells a (δ + S.pos a) := by
  have hs : IsSeedSite U a.castSucc := ⟨a,h,rfl⟩
  have ha : hs.choose = a := Fin.castSucc_injective _ hs.choose_spec.2.symm
  rw [Strings.decoys]
  simp only [combine, source, Fin.lastCases_castSucc, h, ite_true, Node.value.eq_1,
    ← Bool.zero_eq_false, zero_add]
  have noise (l : Fin q) :
      (S.keys l₀).noise α a.castSucc 0 l δ =
      if l = l₀ then S.cells a (δ + S.pos a) else 0 := by
    simp only [Strings.noise, keys, dite_eq_left hs, ha]
    rfl
  simp only [noise, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

open Classical in
/-- Evaluate the original circuit, with arbitrary prescribed old seed bits. -/
def run (U : SeededCircuit n) (s : Fin U.size → Bool) (α : Input n) (g : Fin U.size) : Bool :=
  if U.IsSeed g then s g else
    let earlier := fun a : Fin U.size => if _lt : a < g then run U s α a else false
    (U.circuit.type g).apply ((U.circuit.arg g 0).value α earlier) ((U.circuit.arg g 1).value α earlier)
termination_by g.val
decreasing_by exact _lt

def Source.world (l₀ : Fin q) : World U q m where
  key := S.keys l₀
  f α := run U S.oldSeed α U.output
  y z := run U S.oldSeed z.1 z.2

def Correct (x : World U q m) : Prop := ∀ α g, U.constraint x.f α g x.y

theorem Source.value (l₀ : Fin q) (α : Input n) (a : Fin U.size) :
    (S.world l₀).value α a = run U S.oldSeed α a := by
  by_cases out : a = U.output
  · simp [Situation.value, SeededCircuit.value, out, world]
  by_cases seed : U.IsSeed a
  · simp only [Situation.value, SeededCircuit.value, ite_eq_right out, SeededCircuit.var,
      ite_eq_left seed, world]
    rw [run,run]
    simp [seed]
  · simp [Situation.value, SeededCircuit.value, out, SeededCircuit.var, seed, world]

theorem Source.correct (l₀ : Fin q) : Correct (S.world l₀) := by
  intro α g gate
  have arg (i : Fin 2) :
      (U.circuit.arg g i).value α ((S.world l₀).value α) =
      (U.circuit.arg g i).value α (fun a => if _lt : a < g then run U S.oldSeed α a else false) := by
    cases h : U.circuit.arg g i with
    | const => rfl
    | input => rfl
    | gate a =>
      rw [Node.value,Node.value,S.value,dite_eq_left (U.circuit.acyclic _ _ _ h)]
  change U.circuit.CorrectAt α ((S.world l₀).value α) g
  rw [Circuit.CorrectAt,S.value,arg,arg]
  exact (run.eq_1 U S.oldSeed α g).trans (ite_eq_right gate)

/-- Arbitrary shared cells at every seed are simultaneously the *actual*
    Layer.copy wires at the completed world, on all rows. -/
theorem Source.copy (l₀ : Fin q) (a : Fin U.size) (h : U.IsSeed a)
    (σ : Pos m) (α : Input n) :
    (universal U q m).copy a σ (S.world l₀) α = S.cells a σ := by
  have eq : (universal U q m).strings (S.world l₀).key = S.keys l₀ := rfl
  rw [Layer.copy, eq, S.pointer l₀ a h, S.value, run, ite_eq_left h, hide]
  split
  · rename_i same
    exact congrArg (S.cells a) same.symm
  · rw [S.seedDecoy l₀ a h, sub_add_cancel]

variable {Key : Type} (G : Layer U q m Key)

/-- The other use of the labels. Substitute the tables of an actual
    generator on the whole key space, retaining arbitrary y and f. -/
def specialize (x : Situation U (Keys U q Key)) : World U q m :=
  ⟨G.strings x.key, x.f, x.y⟩

theorem specialized_copy (a : Fin U.size) (σ : Pos m) (x : Situation U (Keys U q Key)) (α : Input n) :
    (universal U q m).copy a σ (specialize G x) α = G.copy a σ x α := rfl

theorem specialized_rule {P : World U q m → Input n → Prop}
    (h : (U.disguise (Key := Keys U q (Full n q m)) (fun _ => True)).Holds P)
    (allowed : Wire (Situation U (Keys U q Key)) n → Prop) :
    (U.disguise allowed).Holds (fun x α => P (specialize G x) α) := by
  rcases h with yes | ⟨_, ⟨a,rfl⟩, imp⟩
  · exact .inl fun x α => yes (specialize G x) α
  · exact .inr ⟨_, ⟨a,rfl⟩, fun x α => imp (specialize G x) α⟩

end Impact172

#print axioms Impact172.Source.ordinary
#print axioms Impact172.Source.seedShare
#print axioms Impact172.Source.pointer
#print axioms Impact172.Source.seedDecoy
#print axioms Impact172.Source.correct
#print axioms Impact172.Source.copy
#print axioms Impact172.specialized_copy
#print axioms Impact172.specialized_rule
