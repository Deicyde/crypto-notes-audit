/- Additional marginal estimates on the same normalized state. -/
noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {V : Type} [Fintype V] [DecidableEq V] {s : V → ℕ} {B : Finset V} {𝓦 : Finset (Finset V)}

structure Naming.Covered (n : Naming α s) (J : Finset α) (W : Finset V) : Prop where
  only : ∀ x ∈ J, n.label x ∈ W ∧ 1 ≤ n.index x ∧ n.index x ≤ s (n.label x)
  all : ∀ v ∈ W, ∃ x ∈ n.tested v, x ∈ J
  room : ∀ v ∈ W, 1 < (n.tested v \ J).card

local notation "q" => (Fintype.card V : ℝ)
namespace Setting
variable [Nonempty V] {n : Naming α s} {σ : Setting d n} {C : Op (Config d)} {k e₁ : ℝ}

theorem IsFlattened.audit_marginals {L : Layout s B 𝓦} {θ : Ket (Config d)}
    (flat : σ.IsFlattened L θ) (test : IsEqualityTest σ.Ω univ n.tested C k e₁)
    {W : Finset V} (hW : W ∈ 𝓦) {J : Finset α} (shows : n.Covered J W) :
    MinEntropyGE (glue (C *ᵥ θ) (n.glued B)) (sides J ∅) (σ.h W + σ.h B - 5 * q * σ.η) ∧
      MaxEntropyLE (glue (C *ᵥ θ) (n.glued B)) (sides J ∅) (σ.h W - σ.h B + 5 * q * σ.η) := by
  have only := shows.only
  have slots := L.tested W hW
  have swap (v : V) : Interchangeable (n.tested v) (n.row W (L.slot W)) J := by
    by_cases hv : v ∈ W
    · obtain ⟨x, hx, ne⟩ := exists_mem_ne (shows.room v hv) (n.sys v (L.slot W v))
      obtain ⟨mem,out⟩ := mem_sdiff.1 hx
      refine .inr ⟨⟨n.sys v (L.slot W v), by indices n⟩, shows.all v hv, x, mem, ?_, out⟩
      intro contains
      have label := (n.mem_tested.1 mem).1
      have eq := (n.mem_row.1 contains).2
      have named := n.sys_eq x (n.mem_tested.1 mem).2.1
      rw [eq, label] at named
      exact ne named.symm
    · exact .inl (by indices n)
  have moved := test.schmidt_le (by indices n) (fun v _ => swap v) θ
  have apart : Disjoint J (n.glued B) := by unfold Naming.glued; indices n
  have glued : MinEntropyGE (C *ᵥ θ) (n.glued B) (σ.h B - 3 * q * σ.η) :=
    flat.glued.mulVec test.actsOn test.small (.inr (n.disjoint_tested_glued B))
  exact ⟨(((flat.reserved W hW).min.of_le moved.1).glue glued apart).mono (by linarith),
    (((flat.reserved W hW).max.of_le moved.2).glue glued apart).mono (by linarith)⟩

theorem audit_wide (σ : Setting d n) (L : Layout s B 𝓦) {t : ℕ} (largest : ∀ v, s v ≤ t)
    (small : (𝓦.card + 3 + q * (9 * t + 5)) * σ.e ≤ 1 / 2) :
    ∃ ω : State (α × Bool), ThreeProperties n B 𝓦 ω.entropy σ.h (q * (16 * t + 33) * σ.η) ∧
      ∀ W ∈ 𝓦, ∀ J, n.Covered J W →
        |ω.entropy (sides J ∅) - σ.h W| ≤ q * (16 * t + 33) * σ.η ∧
        |ω.entropy (sides ∅ J) - σ.h W| ≤ q * (16 * t + 33) * σ.η := by
  obtain ⟨G, gentle, flat⟩ := σ.exists_flattened L
  obtain ⟨C, test⟩ := σ.exists_equalityTest largest
  let ψ := C *ᵥ G *ᵥ σ.Ω
  let ξ := glue ψ (n.glued B)
  obtain ⟨ω, lower, upper⟩ := exists_normalized (ξ := ξ) (le_norm_glue test gentle (by linarith) B)
  have nonneg := σ.η_nonneg.trans σ.η_le
  refine ⟨ω, ⟨fun W hW J shows => ?narrow, ⟨?hi, ?lo⟩, fun v hv => ?pair⟩, fun W hW J shows => ?wide⟩
  case narrow =>
    obtain ⟨mn, mx⟩ := flat.marginals test hW shows
    have mirror := schmidt_glue_mirror ψ (n.glued B) J
    exact ⟨abs_le.2 ⟨by linarith [lower mn], by linarith [upper mx]⟩,
      abs_le.2 ⟨by linarith [lower (mn.of_le mirror.1.le)], by linarith [upper (mx.of_le mirror.2.le)]⟩⟩
  case wide =>
    obtain ⟨mn, mx⟩ := flat.audit_marginals test hW shows
    have mirror := schmidt_glue_mirror ψ (n.glued B) J
    exact ⟨abs_le.2 ⟨by linarith [lower mn], by linarith [upper mx]⟩,
      abs_le.2 ⟨by linarith [lower (mn.of_le mirror.1.le)], by linarith [upper (mx.of_le mirror.2.le)]⟩⟩
  case hi =>
    have short := (opNorm_le_one_iff.1 test.small _).trans (gentle.norm_le_one σ.typical.unit)
    have bound := upper (maxEntropyLE_glue_half short).compl
    rw [compl_sides, compl_compl, compl_empty] at bound
    linarith
  case lo => linarith [lower (flat.independence test)]
  case pair => linarith [upper (flat.agreement test hv)]

end Setting
end QuantumEntropy
#print axioms QuantumEntropy.Setting.IsFlattened.audit_marginals
#print axioms QuantumEntropy.Setting.audit_wide
