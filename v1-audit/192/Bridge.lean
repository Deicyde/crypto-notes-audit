import Interface
namespace WordEquations.Double

variable {α : Type}

def front (i : ℕ) := 2*i

def back (u v : List ℕ) (i : ℕ) :=
  if i ∈ u ∧ i ∈ v then 2*i+1 else 2*i

theorem half_front (i : ℕ) : front i / 2 = i := by unfold front; omega

theorem half_back (u v : List ℕ) (i : ℕ) : back u v i / 2 = i := by
  unfold back; split <;> omega

theorem distinct {u v : List ℕ} (hu : u.Nodup) (hv : v.Nodup) :
    (u.map front ++ v.map (back u v)).Nodup := by
  refine List.nodup_append.mpr ⟨hu.map (show Function.LeftInverse (· / 2) front from half_front).injective,
    hv.map (show Function.LeftInverse (· / 2) (back u v) from half_back u v).injective, ?_⟩
  intro m hm n hn eq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
  have same : i = j := (half_front i).symm.trans ((congrArg (fun x : ℕ => x / 2) eq).trans (half_back u v j))
  subst j
  simp only [front, back, if_pos (And.intro hi hj)] at eq
  omega

theorem sameNames (u v : List ℕ) (m : ℕ) :
    m ∈ u.map front ++ v.map (back u v) → m ∈ v.map front ++ u.map (back u v) := by
  simp only [List.mem_append, List.mem_map]
  rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · by_cases h : i ∈ v
    · exact .inl ⟨i, h, rfl⟩
    · exact .inr ⟨i, hi, by simp [back, h, front]⟩
  · by_cases h : i ∈ u
    · exact .inr ⟨i, h, rfl⟩
    · exact .inl ⟨i, hi, by simp [back, h, front]⟩

def twin (I : ConstrainedEquation α) : ConstrainedEquation α :=
  let L := I.equation.left
  let R := I.equation.right
  let g := back (occurrences L) (occurrences R)
  let U := renameVars front L
  let V := renameVars front R
  ⟨⟨U ++ renameVars g R, V ++ renameVars g L⟩,
    (lengthForm U).sub (lengthForm V) :: I.constraints.map (AffineForm.rename front)⟩

theorem strict {I : ConstrainedEquation α} (h : I.equation.IsRegular) :
    (twin I).pad.IsStrictlyRegular := by
  apply ConstrainedEquation.isStrictlyRegular_pad
  simp only [twin, WordEquation.IsStrictlyRegular, occurrences_append, occurrences_renameVars]
  have rev (u v : List ℕ) : back u v = back v u := by funext i; simp [back, and_comm]
  have h' := distinct h.2 h.1
  rw [rev] at h'
  refine ⟨distinct h.1 h.2, (List.perm_ext_iff_of_nodup (distinct h.1 h.2) h').mpr fun m => ?_⟩
  constructor
  · exact sameNames _ _ _
  · rw [rev]; exact sameNames _ _ _

theorem first {I : ConstrainedEquation α} (h : 0 ∈ I.equation.variables) :
    0 ∈ (twin I).pad.equation.variables := by
  apply ConstrainedEquation.variables_subset_pad
  simp only [twin, WordEquation.variables, occurrences_append, occurrences_renameVars, List.mem_append]
  rcases List.mem_append.mp h with h | h
  · exact .inl (.inl (List.mem_map.mpr ⟨0, h, rfl⟩))
  · exact .inr (.inl (List.mem_map.mpr ⟨0, h, rfl⟩))

theorem solution (I : ConstrainedEquation α) (τ : ℕ → List α) :
    (twin I).pad.IsSolution τ ↔
      I.IsSolution (fun n => τ (front n)) ∧
      I.equation.IsSolution (fun n => τ (back (occurrences I.equation.left) (occurrences I.equation.right) n)) := by
  rw [ConstrainedEquation.isSolution_pad]
  simp only [twin, ConstrainedEquation.IsSolution, WordEquation.IsSolution, substitute_append,
    List.forall_mem_cons, List.forall_mem_map, AffineForm.eval_sub, eval_lengthForm, sub_eq_zero,
    Nat.cast_inj, AffineForm.eval_rename, substitute_renameVars]
  constructor
  · rintro ⟨eq, len, hs⟩
    exact ⟨⟨(List.append_inj eq len).1, hs⟩, (List.append_inj eq len).2.symm⟩
  · rintro ⟨⟨e, hs⟩, f⟩
    exact ⟨by rw [e, f], congrArg List.length e, hs⟩

theorem exactLengths (I : ConstrainedEquation α) :
    (twin I).pad.firstLengths = I.firstLengths := by
  ext n
  constructor
  · rintro ⟨τ, hτ, hn⟩
    exact ⟨_, ((solution I τ).mp hτ).1, hn⟩
  · rintro ⟨σ, hσ, hn⟩
    refine ⟨fun m => σ (m / 2), (solution I _).mpr ?_, by simpa using hn⟩
    simpa only [half_front, half_back] using And.intro hσ hσ.1

end WordEquations.Double

namespace WordEquations.Double

variable {α : Type}

def test (I : ConstrainedEquation α) (n : ℕ) : ConstrainedEquation α :=
  ⟨I.equation, ⟨[(-1, 0)], n⟩ :: I.constraints⟩

theorem test_regular {I : ConstrainedEquation α} (h : I.IsStrictlyRegular)
    (occurs : 0 ∈ I.equation.variables) (n : ℕ) : (test I n).IsStrictlyRegular := by
  refine ⟨h.1, ?_⟩
  simp only [test, List.forall_mem_cons]
  exact ⟨by simpa using occurs, h.2⟩

theorem test_correct (I : ConstrainedEquation α) (n : ℕ) :
    (∃ σ, (test I n).IsSolution σ) ↔ n ∈ I.firstLengths := by
  apply exists_congr
  intro σ
  simp only [test, ConstrainedEquation.IsSolution, List.forall_mem_cons, AffineForm.eval]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_one_mul]
  constructor
  · rintro ⟨e, eq, h⟩; exact ⟨⟨e, h⟩, by omega⟩
  · rintro ⟨⟨e, h⟩, eq⟩; exact ⟨e, by omega, h⟩

theorem test_prim [Primcodable α] (I : ConstrainedEquation α) : Primrec (test I) := by
  have cast : Primrec fun n : ℕ => (n : ℤ) := Primrec.encode_iff.mp Primrec.nat_double
  have form : Primrec fun n : ℕ => (⟨[(-1, 0)], n⟩ : AffineForm ℕ) := by
    apply Primrec.encode_iff.mp
    exact Primrec.encode.comp ((Primrec.const ([(-1, 0)] : List (ℤ × ℕ))).pair cast)
  apply Primrec.encode_iff.mp
  exact Primrec.encode.comp ((Primrec.const I.equation).pair
    (Primrec.list_cons.comp form (.const I.constraints)))

theorem decides [Primcodable α] (I : ConstrainedEquation α) (S : Set (ConstrainedEquation α))
    (always : ∀ n, test I n ∈ S)
    (h : Complexity.ComputablePredOn S fun J => ∃ σ, J.IsSolution σ) :
    ComputablePred (· ∈ I.firstLengths) := by
  classical
  obtain ⟨F, recF, answers⟩ := h
  have p : ComputablePred fun n => ∃ σ, (test I n).IsSolution σ := by
    refine ⟨fun _ => Classical.propDecidable _, (recF.comp (test_prim I).to_comp).of_eq_tot ?_⟩
    intro n
    exact answers ⟨_, always n⟩
  exact p.of_eq (test_correct I)

end WordEquations.Double

namespace WordEquations.Double

variable {α β γ : Type}

def letters (e : α → β) (p : Pattern α) : Pattern β := p.map (Sum.map e id)

def transport (e : α → β) (I : ConstrainedEquation α) : ConstrainedEquation β :=
  ⟨⟨letters e I.equation.left, letters e I.equation.right⟩, I.constraints⟩

theorem positions (e : α → β) (p : Pattern α) : occurrences (letters e p) = occurrences p := by
  induction p with
  | nil => rfl
  | cons s p ih => cases s <;> simp [letters] at ih ⊢ <;> exact ih

theorem word (e : α → β) (σ : ℕ → List α) (p : Pattern α) :
    substitute (fun i => (σ i).map e) (letters e p) = (substitute σ p).map e := by
  induction p with
  | nil => rfl
  | cons s p ih => cases s <;> simp [letters] at ih ⊢ <;> exact ih

theorem preserves (e : α → β) (I : ConstrainedEquation α) :
    I.firstLengths ⊆ (transport e I).firstLengths := by
  rintro n ⟨σ, ⟨eq, hs⟩, hn⟩
  refine ⟨fun i => (σ i).map e, ⟨?_, ?_⟩, by simpa using hn⟩
  · simp only [transport, WordEquation.IsSolution, word]
    exact congrArg (List.map e) eq
  · simpa only [transport, List.length_map] using hs

theorem undo (e : α → β) (r : β → α) (h : Function.LeftInverse r e) (p : Pattern α) :
    letters r (letters e p) = p := by
  induction p with
  | nil => rfl
  | cons s p ih => cases s <;> simp [letters, h _] at ih ⊢ <;> exact ih

theorem move (α : Type) [Nontrivial α] (I : ConstrainedEquation Bool) (reg : I.equation.IsRegular)
    (occurs : 0 ∈ I.equation.variables) :
    ∃ J : ConstrainedEquation α, J.equation.IsRegular ∧ 0 ∈ J.equation.variables ∧ J.firstLengths = I.firstLengths := by
  classical
  obtain ⟨a, b, ab⟩ := exists_pair_ne α
  let e : Bool → α := fun y => if y then a else b
  let r : α → Bool := fun x => decide (x = a)
  have h : Function.LeftInverse r e := by intro y; cases y <;> simp [e, r, Ne.symm ab]
  refine ⟨transport e I, ?_, ?_, Set.Subset.antisymm ?_ (preserves e I)⟩
  · simpa only [transport, WordEquation.IsRegular, positions] using reg
  · simpa only [transport, WordEquation.variables, positions] using occurs
  · have inv : transport r (transport e I) = I := by simp [transport, undo e r h]
    simpa only [inv] using preserves r (transport e I)

end WordEquations.Double
