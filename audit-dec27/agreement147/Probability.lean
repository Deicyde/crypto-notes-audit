import Digits
import Numbers

/- Transfer the kernel-checked integer inequality to the actual upstream
   uniform law. We only need inputs inside the band. -/
noncomputable section
namespace Numbers147
open Finset Complexity ParityThreshold Digits147

theorem oneStep (n k : ℕ) : next n k (n.choose k) = n.choose (k+1) := by
  rw [next, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem advance_eq (n k : ℕ) : advance n k = n.choose k := by
  induction k with
  | zero => simp [advance]
  | succ k ih => rw [advance,ih,oneStep]

def toBits {n : ℕ} (s : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ s)

theorem recover {n : ℕ} (s : Finset (Fin n)) : univ.filter (fun i => toBits s i) = s := by
  ext
  simp [toBits]

def band (n k m : ℕ) : Finset (Fin n → Bool) :=
  {x | k ≤ #{i | x i} ∧ #{i | x i} < k + m}

theorem single (n k : ℕ) : #(band n k 1) = n.choose k := by
  have eq : band n k 1 = (powersetCard k (univ : Finset (Fin n))).image toBits := by
    ext x
    simp only [band, mem_filter, mem_univ,true_and,mem_image,mem_powersetCard,subset_univ]
    constructor
    · intro h
      refine ⟨univ.filter (fun i => x i), by omega, ?_⟩
      funext i
      simp [toBits]
    · rintro ⟨s,eq,rfl⟩
      rw [recover,eq]
      omega
  have inj : Function.Injective (@toBits n) := Function.LeftInverse.injective
    (g := fun x : Fin n → Bool => univ.filter (fun i => x i)) recover
  rw [eq,card_image_of_injective _ inj,card_powersetCard,card_univ,Fintype.card_fin]

theorem count (n k m : ℕ) : #(band n k m) = total n k (n.choose k) m := by
  induction m generalizing k with
  | zero => simp [band,total]
  | succ m ih =>
    have eq : band n k (m+1) = band n k 1 ∪ band n (k+1) m := by
      ext x
      simp only [band,mem_filter,mem_univ,true_and,mem_union]
      omega
    have d : Disjoint (band n k 1) (band n (k+1) m) := by
      apply disjoint_left.mpr
      intro x a b
      simp only [band,mem_filter,mem_univ,true_and] at a b
      omega
    rw [eq,card_union_of_disjoint d,single,ih,total,oneStep]

theorem probability (n k m : ℕ)
    (h : 99 * 2^n ≤ 100 * total n k (advance n k) m) :
    99 / 100 ≤ (unif (Fin n → Bool)).pr (· ∈ band n k m) := by
  rw [pr_unif_mem,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      div_le_div_iff₀ (by norm_num) (by positivity), count, mul_comm _ (100 : ℝ)]
  rw [advance_eq] at h
  exact_mod_cast h

theorem onBand {n k m : ℕ} {f : (Fin n → Bool) → Bool}
    (correct : ∀ x, f x = decide (Odd (k + min (#{i | x i} - k) (m-1))))
    (h : 99 * 2^n ≤ 100 * total n k (advance n k) m) :
    99 / 100 ≤ (unif (Fin n → Bool)).pr fun x => f x = parity n x := by
  refine (probability n k m h).trans (Law.pr_mono _ fun x hx => ?_)
  have range := (mem_filter.mp hx).2
  rw [correct,show k + min (#{i | x i} - k) (m-1) = #{i | x i} by omega]
  rfl

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
theorem nine99 :
    ∃ f, InSizeDepth .threshold f 9 4 ∧
      99 / 100 ≤ (unif (Fin 999 → Bool)).pr fun x => f x = parity 999 x := by
  obtain ⟨f,circuit,correct⟩ := nine
  exact ⟨f,circuit.mono_gates smallWeights.threshold,
    onBand (n := 999) (k := 452) (m := 96) correct enough⟩

#print axioms oneStep
#print axioms advance_eq
#print axioms recover
#print axioms single
#print axioms count
#print axioms probability
#print axioms onBand
#print axioms nine99
end Numbers147
