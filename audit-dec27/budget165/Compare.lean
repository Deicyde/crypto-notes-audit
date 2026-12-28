namespace RamLinearTime.Budget
open Complexity.WordRAM Clock165

def Full (M V : Machine) (d C K : ℕ) : Prop :=
  ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d →
    Library.Body M V K x t (certificateLength C t)

theorem original : Speedup ↔ ∀ (M : Machine) (d : ℕ), ∃ V C K, Full M V d C K :=
  Iff.rfl

/-- Retain only the second conjunct of the contract. -/
def AcceptOnly (M V : Machine) (d C K : ℕ) : Prop :=
  ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d →
    let m := certificateLength C t
    let w := V.wordLength x.entries
    M.Outputs x.entries [1] t ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w,
      V.program.Outputs w ([x.length,t] ++ x.entries ++ y ++ [u]) [] [1] (K*m)

theorem forget {M V : Machine} {d C K : ℕ} (h : Full M V d C K) :
    AcceptOnly M V d C K := fun x t a b => (h x t a b).2

/-- The running-time allocation crosses 256 exactly when the source deadline does. -/
theorem budget {t : ℕ} (lo : 2 ≤ t) : 256 ≤ certificateLength 4 t ↔ 256 ≤ t := by
  have t3 : tower 3 = 16 := by
    rw [tower_succ 2, tower_succ 1, tower_succ 0, tower_zero]
    decide
  have t4 : tower 4 = 65536 := by rw [tower_succ 3, t3]; decide
  have iff := certificateLength_le_iff (C := 4) (m := 255) lo
  by_cases short : t ≤ 16
  · have := logStar_pos lo
    omega
  by_cases medium : t ≤ 65536
  · have a : 3 < logStar t := lt_logStar_iff.mpr (by omega)
    have b : logStar t ≤ 4 := logStar_le_iff.mpr (by omega)
    omega
  by_cases small : logStar t ≤ 255
  · omega
  have large : 255 * logStar t < 4 * t := by
    apply lt_of_lt_of_le _ (logStar_sq_le (t := t) (by omega))
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (logStar_pos lo)
  omega

private theorem positive (M : Machine) (xs : List ℕ) : 0 < M.wordLength xs := by
  unfold Machine.wordLength
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

private theorem source (x : Input) (t : ℕ) : slow.Outputs x.entries [1] t ↔ 256 ≤ t :=
  slow_iff _ (positive slow _) _ _

private theorem empty_valid (m w : ℕ) : List.replicate m 0 ∈ strings (2^w) m := by
  refine ⟨List.length_replicate, fun q h => ?_⟩
  rw [(List.mem_replicate.mp h).2]
  exact Nat.two_pow_pos _

theorem narrow (d : ℕ) : AcceptOnly slow slow d 4 1 := by
  intro x t lo _
  have same (y : List ℕ) (u : ℕ) :
      slow.program.Outputs (slow.wordLength x.entries) ([x.length,t] ++ x.entries ++ y ++ [u])
        [] [1] (1 * certificateLength 4 t) ↔ 256 ≤ t := by
    rw [one_mul, slow_iff _ (positive slow _), budget (x.two_le.trans lo)]
  constructor
  · intro yes
    exact ⟨List.replicate (certificateLength 4 t) 0, empty_valid _ _, fun u _ => (same _ u).mpr ((source x t).mp yes)⟩
  · rintro ⟨y, _, pass⟩
    exact (source x t).mpr ((same y 0).mp (pass 0 (Nat.two_pow_pos _)))

theorem lower (V : Machine) (C K : ℕ)
    (h : OnPowers fun x t => Library.Body slow V K x t (certificateLength C t)) :
    2 ≤ V.factor + 1 := by
  have early : ¬slow.Outputs sample.entries [1] 128 := fun a =>
    (by decide : ¬256 ≤ 128) ((source sample 128).mp a)
  exact Nat.succ_le_succ (Library.need_width slow V C K sample rfl early
    ((source sample 256).mpr le_rfl) (pair h).1 (pair h).2)

theorem upper : Full slow fast 2 4 1 := by
  intro x t lo hi
  have two := x.two_le.trans lo
  have pos : 5 ≤ certificateLength 4 t := by
    have small : logStar t ≤ t - 1 := logStar_le_iff.mpr (by have := lt_tower (t-1); omega)
    have cut := certificateLength_le_iff (C := 4) (m := 4) two
    omega
  have out (y : List ℕ) (u : ℕ) :
      fast.program.Outputs (fast.wordLength x.entries) ([x.length,t] ++ x.entries ++ y ++ [u])
        [] [if 256 ≤ t then 1 else 0] (1 * certificateLength 4 t) :=
    fast_iff x t hi (x.entries ++ y ++ [u]) _ (by omega)
  constructor
  · intro y _ u _
    have result := out y u
    split at result
    · exact Or.inl result
    · exact Or.inr result
  · rw [source]
    constructor
    · intro yes
      refine ⟨List.replicate (certificateLength 4 t) 0, empty_valid _ _, fun u _ => ?_⟩
      simpa only [ite_eq_left yes] using out (List.replicate (certificateLength 4 t) 0) u
    · rintro ⟨y, _, pass⟩
      have eq := (out y 0).unique (pass 0 (Nat.two_pow_pos _))
      by_contra no
      simp [no] at eq

/-- Same source and d. The lower bound on total tests uses just two deadlines.
    The upper bound and the weaker contract cover every legal integer time. -/
theorem sharp :
    (∀ V C K, Full slow V 2 C K → 2 ≤ V.factor + 1) ∧
    (fast.factor + 1 = 2 ∧ Full slow fast 2 4 1) ∧
    (slow.factor + 1 = 1 ∧ AcceptOnly slow slow 2 4 1) := by
  exact ⟨fun V C K h => lower V C K (fun x t a b _ => h x t a b),
    ⟨rfl, upper⟩, ⟨rfl, narrow 2⟩⟩

#print axioms original
#print axioms forget
#print axioms budget
#print axioms narrow
#print axioms lower
#print axioms upper
#print axioms sharp
end RamLinearTime.Budget
