import Downstream
import Silence

/- A witness to the implication for Theorem 1.1 need never print a
   rejecting verdict, even on a source with both yes and no inputs. -/
namespace RamLinearTime.Effect
open Complexity.WordRAM

def Never (V : Machine) (x : Input) (t : ℕ) (y : List ℕ) (u : ℕ) : Prop :=
  ∀ k, (V.program.run (V.wordLength x.entries) ([x.length,t] ++ x.entries ++ y ++ [u]) [] k).pc <
    V.program.length

def Test (V : Machine) (x : Input) (t : ℕ) (y : List ℕ) (u k : ℕ) : Prop :=
  V.program.Outputs (V.wordLength x.entries) ([x.length,t] ++ x.entries ++ y ++ [u]) [] [1] k

def Quiet (U V : Machine) (a C K : ℕ) : Prop :=
  ∀ x : Input,
    let t := (a+1)*x.length^2
    let m := certificateLength C t
    let r := 2 ^ V.wordLength x.entries
    (U.Outputs x.entries [1] t ↔ ∃ y ∈ strings r m, Convinces V (K*m) x t y) ∧
    ∀ y ∈ strings r m, ∀ u < r, Test V x t y u (K*m) ∨ Never V x t y u

def Alternative : Prop := ∀ (U : Machine) (a : ℕ), ∃ V C K, Quiet U V a C K

theorem from_speedup (h : Speedup) : Alternative := by
  intro U a
  let t (n : ℕ) := (a+1)*n^2
  have ht : Constructible t := fun _ _ _ => by dsimp only [t]; const_time
  have lower (n : ℕ) : n ≤ t n :=
    (Nat.le_self_pow two_ne_zero n).trans (Nat.le_mul_of_pos_left _ a.succ_pos)
  obtain ⟨d, upper⟩ := exists_lt_pow (n := Input.length) Input.two_le _ ht.le_pow
  obtain ⟨V, C, K, ok⟩ := h U d
  let W : Machine := ⟨Silence165.mute V.program, V.factor⟩
  refine ⟨W,C,2*K,fun x => ?_⟩
  let T := t x.length
  let m := certificateLength C T
  let r := 2 ^ V.wordLength x.entries
  obtain ⟨verdicts,iff⟩ := ok x _ (lower _) (upper _).le
  have agrees (y : List ℕ) (hy : y ∈ strings r m) (u : ℕ) (hu : u < r) :
      (Test V x T y u (K*m) ∧ Test W x T y u (2*K*m)) ∨
        Never W x T y u := by
    rcases verdicts y hy u hu with yes | no
    · left
      refine ⟨yes,?_⟩
      rw [Nat.mul_assoc]
      exact Silence165.yes yes
    · exact .inr (Silence165.no no)
  constructor
  · rw [iff]
    constructor
    · rintro ⟨y,hy,all⟩
      refine ⟨y,hy,fun u hu => ?_⟩
      rw [Nat.mul_assoc]
      exact Silence165.yes (all u hu)
    · rintro ⟨y,hy,all⟩
      refine ⟨y,hy,fun u hu => ?_⟩
      rcases agrees y hy u hu with hyes | hno
      · exact hyes.1
      · exact False.elim ((hno (2*K*m)).not_ge (all u hu).1)
  · exact fun y hy u hu => (agrees y hy u hu).imp And.right id

theorem some_test_never_halts {U V : Machine} {a C K : ℕ} (ok : Quiet U V a C K) (x : Input)
    (no : ¬ U.Outputs x.entries [1] ((a+1)*x.length^2)) :
    ∀ y ∈ strings (2^V.wordLength x.entries) (certificateLength C ((a+1)*x.length^2)),
      ∃ u < 2^V.wordLength x.entries, Never V x ((a+1)*x.length^2) y u := by
  intro y hy
  by_contra! none
  exact no ((ok x).1.mpr ⟨y,hy,fun u hu => ((ok x).2 y hy u hu).resolve_right (none u hu)⟩)

theorem enough (h : Alternative) : Separation := by
  apply separation_from_clock
  intro U a
  obtain ⟨V,C,K,ok⟩ := h U a
  exact ⟨V,C,K,fun x => (ok x).1⟩

#print axioms from_speedup
#print axioms some_test_never_halts
#print axioms enough
end RamLinearTime.Effect
