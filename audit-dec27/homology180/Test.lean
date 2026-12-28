import Cosets

/-! For the graph matrices the binary minimum test and graph isomorphism
are equivalent at every common side of at least two containing both inputs. -/
namespace MappingClasses.Hardness.Audit180
open Finset Sum Edge180
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def permute (σ : Equiv.Perm ι) : Bits ι ≃+ Bits ι where
  toFun x e := x (σ.symm e.1,σ.symm e.2)
  invFun x e := x (σ e.1, σ e.2)
  left_inv x := by funext e; simp
  right_inv x := by funext e; simp
  map_add' _ _ := rfl

theorem change_indices {D D' : ι × ι → ℕ} (σ : Equiv.Perm ι)
    (same : ∀ i j, D' (σ i, σ j) = D (i,j)) (a b : ι × ι → ℤ)
    (relabel : ∀ i j, b (σ i,σ j) = a (i,j)) :
    matrixForm D' b b = matrixForm D a a := by
  have rows (i : ι) : (∑ j, b (σ i,j)) = ∑ j, a (i,j) := by
    rw [← Equiv.sum_comp σ (fun j => b (σ i,j))]
    simp only [relabel]
  have cols (j : ι) : (∑ i, b (i,σ j)) = ∑ i, a (i,j) := by
    rw [← Equiv.sum_comp σ (fun i => b (i,σ j))]
    simp only [relabel]
  rw [expand,expand]
  simp only [energy,Fintype.sum_sum_type,weights,measure,elim_inl,elim_inr,row,col]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · exact Fintype.sum_equiv σ.symm _ _ (fun i => by
        obtain ⟨j,rfl⟩ := σ.surjective i
        simp only [σ.symm_apply_apply,rows])
    · exact Fintype.sum_equiv σ.symm _ _ (fun i => by
        obtain ⟨j,rfl⟩ := σ.surjective i
        simp only [σ.symm_apply_apply,cols])
  · symm
    exact Fintype.sum_equiv (σ.prodCongr σ) _ _ (by
      rintro ⟨i,j⟩
      simp only [Equiv.prodCongr_apply, Prod.map, same, relabel])

theorem transport {D D' : ι × ι → ℕ} (σ : Equiv.Perm ι)
    (same : ∀ i j, D' (σ i, σ j) = D (i,j)) (x : Bits ι) :
    coset D x = coset D' (permute σ x) := by
  ext q
  constructor
  · rintro ⟨a,rfl,rfl⟩
    refine ⟨fun e => a (σ.symm e.1,σ.symm e.2),rfl,?_⟩
    rw [change_indices σ same a _ (by simp)]
  · rintro ⟨b,rb,rfl⟩
    refine ⟨fun e => b (σ e.1,σ e.2),?_,?_⟩
    · funext e
      have h := congrFun rb (σ e.1,σ e.2)
      simpa [permute, reduce] using h
    · rw [change_indices σ same (fun e => b (σ e.1,σ e.2)) b (fun _ _ => rfl)]

theorem graph_iff {n : ℕ} (two : 2 ≤ n) {G H : GraphCode} (lg : G.1 ≤ n) (lh : H.1 ≤ n) :
    Isomorphic G H ↔ ∃ T : Bits (Fin n) ≃+ Bits (Fin n), ∀ x, ∃ m,
      IsLeast (coset (graphMatrix G n) x) m ∧ IsLeast (coset (graphMatrix H n) (T x)) m := by
  constructor
  · intro h
    obtain ⟨σ,same⟩ := exists_perm_of_isomorphic lg lh h
    refine ⟨permute σ,fun x => ?_⟩
    obtain ⟨m,hm⟩ := exists_minimum G n x
    exact ⟨m,hm,by rw [← transport σ same x]; exact hm⟩
  · rintro ⟨T,same⟩
    exact recover_binary two lg lh T same

theorem exported_size (G H : GraphCode) :
    let m := G.1 + H.1 + 2
    Isomorphic G H ↔ ∃ T : Bits (Fin m) ≃+ Bits (Fin m), ∀ x, ∃ d,
      IsLeast (coset (graphMatrix G m) x) d ∧ IsLeast (coset (graphMatrix H m) (T x)) d := by
  dsimp only
  exact graph_iff (by omega) (by omega) (by omega)

#print axioms change_indices
#print axioms transport
#print axioms graph_iff
#print axioms exported_size
end MappingClasses.Hardness.Audit180
