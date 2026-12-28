import Inputs184

/- The imported wire selector is extracted from Note 184. All claims below
refer to the evaluation convention of the shared netlist type. -/
noncomputable section
namespace Ordering184
open Complexity

variable {n s : ℕ}
def normalized (C : Gates (Fin n) Unit s) : Gates (Fin n) Unit s where
  op := C.op
  left i := source i (C.left i)
  right i := source i (C.right i)
  out := C.out

theorem clean (i : Fin s) (w : Wire n s) :
    ∀ j, source i w = .inr (.inr j) → j < i := by
  rcases w with a | b | g
  · simp [source]
  · simp [source]
  · by_cases h : g < i <;> simp [source,h]

theorem preserves_value (C : Gates (Fin n) Unit s) (x : Fin n → F2) (i : Fin s) :
    (normalized C).value x i = C.value x i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have read (w : Wire n s) :
        (source i w).elim x (Sum.elim id fun j => if j < i then (normalized C).value x j else 0) =
        w.elim x (Sum.elim id fun j => if j < i then C.value x j else 0) := by
      rcases w with a | b | j
      · rfl
      · rfl
      · by_cases h : j < i
        · simp [source,h,ih j h]
        · simp [source,h]
    conv => lhs; rw [Gates.value]
    conv => rhs; rw [Gates.value]
    exact congrArg₂ (C.op i) (read (C.left i)) (read (C.right i))

theorem preserves (C : Gates (Fin n) Unit s) (x : Fin n → F2) :
    (normalized C).run x = C.run x := by
  have eq : (normalized C).value x = C.value x := funext (preserves_value C x)
  unfold Gates.run
  rw [eq]
  rfl

def nand (a b : F2) : F2 := if a = 1 ∧ b = 1 then 0 else 1

/-- List the output gate first, then the two gates producing its input. -/
def forward : Gates (Fin 1) Unit 3 :=
  ⟨fun _ => nand, ![.inr (.inr 2),.inl 0,.inl 0],
      ![.inr (.inr 2),.inl 0,.inr (.inr 1)],fun _ => .inr (.inr 0)⟩

/-- Same directed graph, ordered so every gate source is earlier. -/
def ordered : Gates (Fin 1) Unit 3 :=
  ⟨fun _ => nand, ![.inl 0,.inl 0,.inr (.inr 1)],
      ![.inl 0,.inr (.inr 0),.inr (.inr 1)],fun _ => .inr (.inr 2)⟩

theorem different (x : Fin 1 → F2) : forward.run x () = 1 ∧ ordered.run x () = 0 := by
  have f : forward.value x 0 = 1 := by
    rw [Gates.value]
    simp [forward,nand]
  have a : ordered.value x 0 = nand (x 0) (x 0) := by
    rw [Gates.value]
    rfl
  have b : ordered.value x 1 = 1 := by
    rw [Gates.value]
    unfold ordered at a
    by_cases h : x 0 = 1 <;>
      simp [ordered,nand,h,a]
  have c : ordered.value x 2 = 0 := by
    rw [Gates.value]
    unfold ordered at b
    simp [ordered,nand,show (1:Fin 3) < 2 by decide,b]
  exact ⟨f,c⟩

theorem outcomes : (⟨1,3,forward⟩ ∈ CircuitSAT) ∧ (⟨1,3,ordered⟩ ∉ CircuitSAT) := by
  refine ⟨⟨fun _ => 0,(different _).1⟩,?_⟩
  rintro ⟨x, yes⟩
  exact zero_ne_one ((different x).2.symm.trans yes)

#print axioms clean
#print axioms preserves_value
#print axioms preserves
#print axioms different
#print axioms outcomes
end Ordering184
