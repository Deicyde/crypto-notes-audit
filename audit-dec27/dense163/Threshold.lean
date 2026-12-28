import Hall
import SatTimeSpace.Definitions.Formulas

/-!
The occurrence boundary in the input notation of note 163. We allow
arbitrary signs, repeated clauses and repeated variables in a clause.
Hence a fortiori the result applies when those repeats are prohibited.
-/
namespace Dense163
open SatTimeSpace
open ProofSystems (CNF)
variable {n : ℕ}

def rows (F : Formula (Fin n) (Fin n)) : CNF ℕ :=
  List.ofFn fun i => List.ofFn fun p => ((F i p).1.val, (F i p).2)

theorem rows_sat (F : Formula (Fin n) (Fin n)) : (rows F).Satisfiable ↔ Sat F := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => v i.val,fun i => ?_⟩
    have h := hv _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    obtain ⟨l,mem,eq⟩ := h
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨p,eq⟩
  · rintro ⟨v,hv⟩
    let w (i : ℕ) := if h : i < n then v ⟨i,h⟩ else false
    refine ⟨w,fun C mem => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    obtain ⟨p,ok⟩ := hv i
    refine ⟨_,List.mem_ofFn.mpr ⟨p,rfl⟩,?_⟩
    simpa [w] using ok

def regular (φ : CNF ℕ) : Prop :=
  ∃ (n : ℕ) (F : Formula (Fin n) (Fin n)), ThreeOccurrences F ∧ φ = rows F

theorem regular_sat {φ : CNF ℕ} (h : regular φ) : φ.Satisfiable := by
  obtain ⟨_,F,three,rfl⟩ := h
  exact (rows_sat F).mpr (three_implies_sat F three)

/-- These are the original input relations with the added regularity
condition on the formula (on both formulas for the pair). -/
def single (D : SatTimeSpace.Format) : Problem := fun x b =>
  ∃ φ, regular φ ∧ IsThreeCNF φ ∧ x = D.write φ ∧ (b = true ↔ φ.Satisfiable)

def paired (D : SatTimeSpace.Format) : Problem := fun x b =>
  ∃ φ ψ, regular φ ∧ regular ψ ∧ IsThreeCNF φ ∧ IsThreeCNF ψ ∧
    x = D.write φ ++ D.betweenFormulas ++ D.write ψ ∧
    (b = true ↔ φ.Satisfiable) ∧ (b = false ↔ ψ.Satisfiable)

theorem single_yes {D : SatTimeSpace.Format} {x : List Bool} {b : Bool}
    (h : single D x b) : ThreeSAT D x b ∧ b = true := by
  obtain ⟨φ,reg,three,write,ans⟩ := h
  exact ⟨⟨φ,three,write,ans⟩,ans.mpr (regular_sat reg)⟩

theorem paired_empty (D : SatTimeSpace.Format) (x : List Bool) (b : Bool) : ¬paired D x b := by
  rintro ⟨φ,ψ,left,right,_,_,_,h₁,h₂⟩
  exact (by decide : true ≠ false) ((h₁.mpr (regular_sat left)).symm.trans (h₂.mpr (regular_sat right)))

theorem always_yes {A : Problem} (yes : ∀ x b, A x b → b = true) (c ε : ℝ) :
    RAM.SolvesIn A c ε := by
  let program : List RAM.Instruction := [.halt true]
  refine ⟨program,0,fun x b h _ => ?_⟩
  have one := yes x b h
  subst b
  refine ⟨0,0,by simp only [Nat.cast_zero]; positivity,by simp only [Nat.cast_zero]; positivity,
    rfl,fun t ht => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero ht
  change (RAM.Config.initial 0).InSpace 0
  simp [RAM.Config.InSpace,RAM.Config.initial,Function.support]

theorem both_easy (D : SatTimeSpace.Format) (c ε : ℝ) :
    RAM.SolvesIn (single D) c ε ∧ RAM.SolvesIn (paired D) c ε :=
  ⟨always_yes (fun _ _ h => (single_yes h).2) c ε,
   always_yes (fun x b h => (paired_empty D x b h).elim) c ε⟩

#print axioms rows_sat
#print axioms regular_sat
#print axioms single_yes
#print axioms paired_empty
#print axioms always_yes
#print axioms both_easy
end Dense163
