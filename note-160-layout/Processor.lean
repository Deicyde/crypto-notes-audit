import Effective
import SizeDepth.RAM.Textbook
import SizeDepth.RAM.Speedup

/-!
# A fixed processor extracting just the given layout

Its state is initialized to the number of input bits in one cell. All
subsequent state updates are the identity. Neither the original length
nor any input bit is inspected to get the answer. Uniformity concerns
the processor's five maps, not the separate choice of layout.
-/
namespace SizeDepth.Effective
open Complexity Real

def width (n : Nat) := 2*n.log2+2

def constantState : RAM where
  start w _ k := wordOf w k
  readAddress s := s
  next s _ := s
  writeAddress s := s
  writeData s := s

theorem uniform : constantState.IsUniform := by
  refine InPolySpace.of_polyTime (PTime.polyTime ?_)
  let Ω := Σ w : ℕ, Word w × Word w × Binary ℕ × Binary ℕ
  have hw : PTime enc (fun a : Ω => a.1) := by ptime
  have hk : BTime enc (fun a : Ω => a.2.2.2.2.val) := by ptime
  have hs : PTime enc (fun a : Ω => a.2.1) := by ptime
  exact (ptime_wordOf hw hk).pair (hs.pair (hs.pair (hs.pair hs)))

theorem legal : RAM.InputFits width layout := by
  intro n
  have w : n.log2+1 ≤ width n := by unfold width; omega
  have room : n < 2^width n := Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right Nat.two_pos w)
  have range : 1 ≤ layout n ∧ layout n ≤ 2 := by unfold layout; split <;> omega
  have := show 2 ≤ width n by unfold width; omega
  exact ⟨range.1,by omega,le_trans (by omega : n ≤ 2^width n-1) (Nat.le_mul_of_pos_left _ range.1)⟩

theorem state (w k : Nat) (x : List Bool) (t : Nat) :
    (constantState.run w k x t).1 = wordOf w k := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem correct (x : List Bool) (t : Nat) :
    (constantState.run (width x.length) (layout x.length) x t).1.val.val % 2 = 1 ↔ x ∈ language := by
  have h := (legal x.length).2.1
  have big : layout x.length < 2^width x.length := h.trans_lt Nat.lt_two_pow_self
  rw [state, val_wordOf_of_lt big]
  change layout x.length % 2 = 1 ↔ answer x.length = true
  unfold layout
  cases answer x.length <;> decide

theorem decides (T : Nat → Nat) : constantState.Decides width layout language T :=
  ⟨1,fun x t _ => correct x t⟩

/-- This is the literal RAMSpeedup statement, with k removed only from the
list of functions that must themselves be constructed within a time bound. -/
def WithoutLayoutClock : Prop :=
  ∀ R : RAM, R.IsUniform → ∃ a : ℕ, ∀ (w k t : ℕ → ℕ) (L : Lang), RAM.InputFits w k → (∀ n, 2 ≤ t n) →
    (∀ g ∈ [w, t], ConstructibleIn g fun n => n + ⌈(t n : ℝ) ^ (3 / 4 : ℝ)⌉₊) →
    R.Decides w k L t → L ∈ ATIME fun n => n + ⌈(t n : ℝ) ^ (3 / 4 : ℝ) * (w n + logb 2 (t n)) ^ a⌉₊

theorem clocks (S : Nat → Nat) (long : ∀ n, n ≤ S n) :
    ∀ g ∈ [width, (fun _ => 2)], ConstructibleIn g S := by
  simp only [List.forall_mem_cons]
  exact ⟨constructibleIn_of_btime (by unfold width; polytime) long, InTime.const _, nofun⟩

theorem altered_fails : ¬ WithoutLayoutClock := by
  intro h
  obtain ⟨a,simulate⟩ := h constantState uniform
  apply outside_speedup a
  exact simulate width layout (fun _ => 2) language legal (fun _ => le_rfl)
    (clocks _ (fun _ => Nat.le_add_right ..)) (decides _)

/-- The upstream theorem itself implies the missing input generator is not fast. -/
theorem necessary :
    ¬ ConstructibleIn layout (fun n => n + ⌈(2 : ℝ) ^ (3 / 4 : ℝ)⌉₊) := by
  intro fast
  obtain ⟨a,simulate⟩ := ram_speedup constantState uniform
  apply outside_speedup a
  refine simulate width layout (fun _ => 2) language legal (fun _ => le_rfl) ?_ (decides _)
  intro g hg
  rcases List.mem_cons.mp hg with rfl|h
  · exact clocks _ (fun _ => Nat.le_add_right ..) _ List.mem_cons_self
  rcases List.mem_cons.mp h with rfl|h
  · exact fast
  exact clocks _ (fun _ => Nat.le_add_right ..) _ (List.mem_cons_of_mem _ h)

theorem simultaneous : RAMSpeedup ∧ ¬ WithoutLayoutClock := ⟨ram_speedup,altered_fails⟩

#print axioms uniform
#print axioms legal
#print axioms correct
#print axioms clocks
#print axioms altered_fails
#print axioms necessary
#print axioms simultaneous
end SizeDepth.Effective
