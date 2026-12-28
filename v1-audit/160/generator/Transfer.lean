noncomputable section
namespace SizeDepth.LegalCalls
open Complexity Shared Real

variable {M : TuringMachine} {c e : ℕ} {R S : RAM}

/-- Different output deadlines or space certificates cannot change a
    legal answer from the same deterministic processor. -/
theorem Call.agree {w i : ℕ} {α : Type} [Coded α] {z : α} {s d : Word w}
    (h : Call M c w i z s) (g : Call M e w i z d) : s = d := by
  obtain ⟨⟨_,out⟩,_⟩ := h
  obtain ⟨⟨_,out'⟩,_⟩ := g
  exact encode_injective (out.unique out')

/-- Equality includes every memory cell, also when an address is
    overwritten. The two completions can disagree on every illegal call. -/
theorem same_run (h : Implements M c R) (g : Implements M e S)
    {w k : ℕ} {x : List Bool} (ok : Legal w x.length k) (t : ℕ) :
    R.run w k x t = S.run w k x t := by
  have pos : 0 < w := ok.1.trans ok.2.1
  have read (s : Word w) := (h.read _ pos s).agree (g.read _ pos s)
  have next (s d : Word w) := (h.next _ pos s d).agree (g.next _ pos s d)
  have write (s : Word w) := (h.write _ pos s).agree (g.write _ pos s)
  have data (s : Word w) := (h.data _ pos s).agree (g.data _ pos s)
  induction t with
  | zero => rw [RAM.run, RAM.run, (h.start _ _ _ ok).agree (g.start _ _ _ ok)]
  | succ t ih => simp only [RAM.run, ih, read, next, write, data]

/-- There is one total processor for all implementations and space
    certificates of this legal-call machine, before choosing any schedules. -/
theorem one_processor (h : Implements M c R) :
    ∃ U : RAM, U.IsUniform ∧ ∀ (S : RAM) (e : ℕ), Implements M e S →
      ∀ (w k : ℕ) (x : List Bool), Legal w x.length k →
      ∀ t, U.run w k x t = S.run w k x t := by
  exact ⟨extend R, h.uniform, fun _ _ hS _ _ _ ok t => (extend_run ok t).trans (same_run h hS ok t)⟩

theorem transport {U : RAM} {w k t : ℕ → ℕ} {L : Lang}
    (agree : ∀ (b d : ℕ) (x : List Bool), Legal b x.length d →
      ∀ j, U.run b d x j = R.run b d x j)
    (ok : RAM.InputFits w k) (dec : R.Decides w k L t) : U.Decides w k L t := by
  obtain ⟨d, good⟩ := dec
  refine ⟨d, fun x j late => ?_⟩
  rw [agree _ _ _ (ok x.length)]
  exact good x j late

/-- Theorem 10.3(a) with the exponent quantified directly after the
    generator, even before the space bound of its implementation. -/
theorem fixed_exponent (P : TuringMachine) : ∃ a : ℕ, ∀ R : RAM, ∀ c : ℕ, Implements P c R →
    ∀ (w k t : ℕ → ℕ) (L : Lang), RAM.InputFits w k → (∀ n, 2 ≤ t n) →
    (∀ g ∈ [w, k, t], ConstructibleIn g fun n => n + ⌈(t n : ℝ) ^ (3 / 4 : ℝ)⌉₊) →
    R.Decides w k L t → L ∈ ATIME fun n => n + ⌈(t n : ℝ) ^ (3 / 4 : ℝ) * (w n + logb 2 (t n)) ^ a⌉₊ := by
  by_cases hex : ∃ R c, Implements P c R
  · obtain ⟨R,c,h⟩ := hex
    obtain ⟨U,hU,runs⟩ := one_processor h
    obtain ⟨a,speed⟩ := ram_speedup U hU
    exact ⟨a,fun S e good w k t L fit two make dec =>
      speed w k t L fit two make (transport (runs S e good) fit dec)⟩
  · exact ⟨0,fun R c ok => (hex ⟨R,c,ok⟩).elim⟩

/-- Theorem 10.3(b) uses the very same conversion of legal executions. -/
theorem lower_bound {ε : ℝ} (pos : 0 < ε) (small : ε < 1/3) (h : Implements M c R)
    (w k : ℕ → ℕ) (fit : RAM.InputFits w k) (short : ExponentAtMost w 0)
    (make : ∀ g ∈ [w,k], ConstructibleIn g fun n => n) :
    ¬ R.Decides w k QBF (power (4 / 3 - ε)) := by
  obtain ⟨U,hU,runs⟩ := one_processor h
  exact fun dec => ram_lower_bound ε pos small U hU w k fit short make
    (transport (runs R c h) fit dec)

end SizeDepth.LegalCalls
end
