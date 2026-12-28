noncomputable section
namespace SizeDepth.LegalCalls
open Complexity Shared

/-- A no-tape machine emits the canonical binary encoding of zero.
    The output does not depend on the word width. -/
def nullWord (w : ℕ) : Word w := ⟨⟨0,Nat.two_pow_pos w⟩⟩
theorem null_code (w : ℕ) : encode (nullWord w) = [true,false,false] := by
  change encode (Binary.mk (0 : ℕ)) = _
  decide

def constantMachine : TuringMachine where
  states := 3
  tapes := 0
  start := 0
  action q _ _ :=
    { next := if h : q.val < 2 then some ⟨q.val+1,by omega⟩ else none
      inputMove := .stay
      write := fun _ => none
      move := fun _ => .stay
      print := some (decide (q.val = 0)) }

theorem emits (x : List Bool) (w : ℕ) :
    constantMachine.Outputs x (encode (nullWord w)) 3 := by
  rw [null_code]
  constructor <;> rfl

theorem const_call (w tag : ℕ) {α : Type} [Coded α] (x : α) :
    Call constantMachine 0 w tag x (nullWord w) :=
  ⟨⟨_,emits _ _⟩,fun _ k => Fin.elim0 k⟩

/-- Legal starts are zero. A completion can return any word when the
    layout is invalid. -/
def filled (f : ∀ w, ℕ → ℕ → Word w) : RAM where
  start w n k := if Legal w n k then nullWord w else f w n k
  readAddress := fun {w} _ => nullWord w
  next := fun {w} _ _ => nullWord w
  writeAddress := fun {w} _ => nullWord w
  writeData := fun {w} _ => nullWord w

theorem actual (f : ∀ w, ℕ → ℕ → Word w) : Implements constantMachine 0 (filled f) where
  start w n k ok := by
    simp only [filled, ite_eq_left ok]
    exact const_call _ _ _
  read _ _ _ := const_call _ _ _
  next _ _ _ _ := const_call _ _ _
  write _ _ _ := const_call _ _ _
  data _ _ _ := const_call _ _ _

/-- Actual distinct records at the fitting boundary, with the very
    same legal-call generator. -/
theorem different : ∃ R S : RAM, Implements constantMachine 0 R ∧ Implements constantMachine 0 S ∧
    R.start 1 2 1 ≠ S.start 1 2 1 ∧
    ∀ (w k : ℕ) (x : List Bool), Legal w x.length k → ∀ t, R.run w k x t = S.run w k x t := by
  let f := fun (w _ _ : ℕ) => nullWord w
  let g := fun (w _ _ : ℕ) => (⟨Fin.ofNat _ 1⟩ : Word w)
  exact ⟨filled f, filled g, actual f, actual g, by decide,
    fun _ _ _ ok t => same_run (actual f) (actual g) ok t⟩

/-- Even an everywhere constant legal generator has completions for which
    the upstream all-input uniformity premise is false. -/
theorem strict_single :
    ∃ R : RAM, Implements constantMachine 0 R ∧ ¬R.IsUniform ∧ (extend R).IsUniform := by
  classical
  have : Countable TuringMachine :=
    Function.Surjective.countable (f := TuringMachine.ofString) fun M =>
      let ⟨d,hd⟩ := M.exists_description
      ⟨d ++ [],hd []⟩
  let f (S : Set ℕ) (w n _ : ℕ) : Word w := ⟨Fin.ofNat _ (if n-2 ∈ S then 1 else 0)⟩
  have recover (S : Set ℕ) (i : ℕ) :
      (filled (f S)).start 1 (i+2) 1 = (⟨Fin.ofNat _ 1⟩ : Word 1) ↔ i ∈ S := by
    have bad : ¬Legal 1 (i+2) 1 := by unfold Legal; omega
    simp only [filled, ite_eq_right bad, f, Nat.add_sub_cancel]
    by_cases hi : i ∈ S
    · simp [hi]
    · rw [if_neg hi, iff_false_intro hi]
      decide
  by_contra none
  have all (S : Set ℕ) : (filled (f S)).IsUniform := by
    by_contra bad
    exact none ⟨_,actual (f S),bad,(actual (f S)).uniform⟩
  have run (S : Set ℕ) : ∃ M : TuringMachine, ∀ a : Q, ∃ t,
      M.Outputs (encode a) (encode (answers (filled (f S)) a)) t := by
    obtain ⟨M,c,hM⟩ := all S
    exact ⟨M,fun a => (hM a).1⟩
  choose prog ev using run
  have inj : Function.Injective prog := by
    intro S T same
    ext i
    let a : Q := ⟨1,⟨0⟩,⟨0⟩,⟨i+2⟩,⟨1⟩⟩
    obtain ⟨_,hs⟩ := ev S a
    obtain ⟨_,ht⟩ := ev T a
    rw [same] at hs
    have h : (filled (f S)).start 1 (i+2) 1 = (filled (f T)).start 1 (i+2) 1 :=
      congrArg (fun z : Reply a.1 => z.1) (encode_injective (hs.unique ht))
    rw [← recover S i, ← recover T i, h]
  have : Countable (Set ℕ) := inj.countable
  obtain ⟨p,onto⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective p onto

end SizeDepth.LegalCalls
end
