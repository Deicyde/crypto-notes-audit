import RamLinearTime.InMemory.OfLibrary
import RamLinearTime.InMemory.OnLibrary
import RamLinearTime.Separation

namespace RamLinearTime.InMemory.BranchAudit

noncomputable section
variable {w : ℕ} (p : Program) (x : Input)

def feed (c : Config w) (l : List ℕ) : Config w := { c with guesses := l }

def step (c : Config w) (a : BitVec w) : Config w :=
  feed ((p.fetch c).exec (feed c [a.toNat])) []

/-- Each transition chooses a fresh word. The transition relation stores no future guesses. -/
inductive Reach (w : ℕ) : ℕ → Config w → Prop
  | start : Reach w 0 (p.run w x [] 0)
  | next {t : ℕ} {c : Config w} (h : Reach w t c) (a : BitVec w) :
    Reach w (t+1) (step p c a)

theorem from_list (r : List ℕ) (t : ℕ) :
    Reach p x w t (feed (p.run w x r t) []) := by
  induction t with
  | zero => exact .start
  | succ t ih =>
    let c := p.run w x r t
    have h := Reach.next ih (BitVec.ofNat w (c.guesses.headD 0))
    have eq : feed ((p.fetch c).exec c) [] =
        step p (feed c []) (BitVec.ofNat w (c.guesses.headD 0)) := by
      unfold step
      rw [show p.fetch (feed c []) = p.fetch c from rfl]
      cases p.fetch c <;> try rfl
      simp only [feed, Instr.exec, Config.assign, List.headD_cons, BitVec.ofNat_toNat]
      simp
    rw [Program.run, eq]
    exact h

theorem to_list {t : ℕ} {c : Config w} (h : Reach p x w t c) (s : List ℕ) :
    ∃ r, p.run w x r t = feed c s := by
  induction h generalizing s with
  | start => exact ⟨s, rfl⟩
  | @next t c _ a ih =>
    let l := match p.fetch c with
      | .guess _ => a.toNat :: s
      | _ => s
    obtain ⟨r, hr⟩ := ih l
    refine ⟨r, ?_⟩
    rw [Program.run, hr, show p.fetch (feed c l) = p.fetch c from rfl]
    unfold step l
    cases p.fetch c <;> rfl

def AllBranches (M : Machine) (L : Language) (T : ℕ → ℕ) : Prop :=
  ∀ x : Input, let w := (M.factor+1)*(x.length.log2+1)
    (∀ c, Reach M.program x w (T x.length) c → M.program.fetch c ∈ [.accept,.reject]) ∧
    (x ∈ L ↔ ∃ c, Reach M.program x w (T x.length) c ∧ M.program.fetch c = .accept)

theorem matches_model (M : Machine) (L : Language) (T : ℕ → ℕ) :
    AllBranches M L T ↔ Accepts M L T := by
  constructor
  · intro h x
    let w := (M.factor+1)*(x.length.log2+1)
    refine ⟨?_, (h x).2.trans ?_⟩
    · intro r
      have stop := (h x).1 _ (from_list M.program x (w := w) r (T x.length))
      exact stop
    constructor
    · rintro ⟨c, hc, yes⟩
      obtain ⟨r, hr⟩ := to_list M.program x hc []
      exact ⟨r, by unfold Machine.after; rw [hr]; exact yes⟩
    · rintro ⟨r, hr⟩
      exact ⟨_, from_list M.program x r _, hr⟩
  · intro h x
    refine ⟨?_, (h x).2.trans ?_⟩
    · intro c hc
      obtain ⟨r, hr⟩ := to_list M.program x hc []
      have stop := (h x).1 r
      unfold Machine.after at stop
      rw [hr] at stop
      exact stop
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨_, from_list M.program x r _, hr⟩
    · rintro ⟨c, hc, yes⟩
      obtain ⟨r, hr⟩ := to_list M.program x hc []
      exact ⟨r, by unfold Machine.after; rw [hr]; exact yes⟩

theorem separation_for_branches :
    ∃ L : Language, (∃ (M : Machine) (K : ℕ), AllBranches M L (fun n => K*n)) ∧ ¬ Easy L := by
  obtain ⟨L, mem, hard⟩ := RamLinearTime.separation
  obtain ⟨M,K,h⟩ := subset_NTIME mem
  exact ⟨L, ⟨M,K,(matches_model _ _ _).2 h⟩, fun fast => hard (Easy.library fast)⟩

#print axioms from_list
#print axioms to_list
#print axioms matches_model
#print axioms separation_for_branches
end
end RamLinearTime.InMemory.BranchAudit
