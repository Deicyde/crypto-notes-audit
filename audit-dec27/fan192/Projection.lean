import Layout

open WordEquations
namespace Ring192

def links (b n : Nat) (A : Nat → Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => [(x b i, A i),(A i, y b i)]

def test (b n : Nat) (A : Nat → Nat) : EqualLengthSystem Bool :=
  ⟨[gadget b n],links b n A⟩

theorem literals (σ : Nat → Word) (w : Word) : substitute σ (w.map letter) = w := by
  induction w <;> simp [*]

theorem reading (σ : Nat → Word) (n : Nat) (u v : Nat → Nat) (k : Nat) :
    substitute σ (chain n u v k) =
    join (fun i => σ (u i) ++ (mark (i%n) ++ σ (v i))) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [chain,substitute_append,segment,substitute_var,substitute_nil,
      List.append_nil,literals,join,ih]

def stream (σ : Nat → Word) (f : Nat → Nat) (n i : Nat) := σ (f (i%n))

theorem bridge (b n : Nat) (A : Nat → Nat) (σ : Nat → Word) :
    (test b n A).IsSolution σ ↔
      join (left (stream σ (x b) n) (stream σ (y b) n) n) n =
        join (right (stream σ (x b) n) (stream σ (y b) n) n) n ∧
      ∀ i, i < n → (σ (x b i)).length = (σ (A i)).length ∧
        (σ (A i)).length = (σ (y b i)).length := by
  simp only [test,EqualLengthSystem.IsSolution,forall_eq,
    WordEquation.IsSolution,gadget,reading,links,List.mem_flatMap,List.mem_range,
    List.mem_cons,List.not_mem_nil,or_false]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h i hi
    exact ⟨h _ ⟨i,hi,.inl rfl⟩,h _ ⟨i,hi,.inr rfl⟩⟩
  · rintro h _ ⟨i,hi,rfl|rfl⟩
    · exact (h i hi).1
    · exact (h i hi).2

theorem repeats (σ : Nat → Word) (f : Nat → Nat) (n : Nat) :
    periodic n (stream σ f n) := by
  intro i
  simp [stream]

theorem forced (b n : Nat) (pos : 0 < n) (A : Nat → Nat) (σ : Nat → Word)
    (h : (test b n A).IsSolution σ) :
    ∀ i, i < n → (σ (A i)).length = (σ (A 0)).length := by
  obtain ⟨eq,pairs⟩ := (bridge b n A σ).mp h
  have sizes : ∀ i, (stream σ (x b) n i).length = (stream σ (y b) n i).length := by
    intro i
    obtain ⟨hx,hy⟩ := pairs _ (Nat.mod_lt i pos)
    exact hx.trans hy
  intro i hi
  have same := one_cycle pos (repeats σ (x b) n) (repeats σ (y b) n) sizes eq i 0
  simp only [stream,Nat.mod_eq_of_lt hi,Nat.zero_mod] at same
  exact (pairs i hi).1.symm.trans (same.trans (pairs 0 pos).1)

theorem projection (b n : Nat) (pos : 0 < n) (A : Nat → Nat) (old : ∀ i, i < n → A i < b)
    (τ : Nat → Word) :
    (∃ σ, (∀ i, i < b → σ i = τ i) ∧ (test b n A).IsSolution σ) ↔
      ∀ i, i < n → (τ (A i)).length = (τ (A 0)).length := by
  constructor
  · rintro ⟨σ,same,ok⟩ i hi
    rw [← same _ (old i hi),← same _ (old 0 pos)]
    exact forced b n pos A σ ok i hi
  · intro eq
    let w := List.replicate (τ (A 0)).length false
    let σ (i : Nat) := if i < b then τ i else w
    have small (i : Nat) (hi : i < b) : σ i = τ i := ite_eq_left hi
    have fx (i : Nat) : σ (x b i) = w := ite_eq_right (by unfold x; omega)
    have fy (i : Nat) : σ (y b i) = w := ite_eq_right (by unfold y; omega)
    refine ⟨σ,small,(bridge b n A σ).mpr ⟨?_,?_⟩⟩
    · apply congrArg (fun f => join f n)
      funext i
      simp only [left,right,stream,fx,fy]
    · intro i hi
      rw [small _ (old i hi),fx,fy,eq i hi]
      simp [w]

#print axioms literals
#print axioms reading
#print axioms bridge
#print axioms repeats
#print axioms forced
#print axioms projection
end Ring192
