import Top
open ProofSystems MonotoneMatching
namespace Cover153
variable {v n J : Nat} {F : CNF (Fin v)}

theorem unique_false {x y : Fin v → Bool} (h : Full F x) {A : Clause (Fin v)}
    (a : A ∈ F) (fx : ¬A.Holds x) (fy : ¬A.Holds y) : x = y := by
  funext i
  obtain ⟨⟨j,b⟩,m,rfl⟩ := List.mem_map.mp (h A a fx i)
  have h₁ : x j ≠ b := fun eq => fx ⟨_,m,eq⟩
  have h₂ : y j ≠ b := fun eq => fy ⟨_,m,eq⟩
  change x j = y j
  cases b <;> cases e : x j <;> cases f : y j <;> simp_all

def bits (a : Fin (2^v)) (i : Fin v) := a.val.testBit i.val

theorem codes {a b : Fin (2^v)} (h : bits (v := v) a = bits b) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < v
  · exact congrFun h ⟨i,hi⟩
  · have bound : 2^v ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt bound),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt bound)]

theorem counting {m : Nat} (f : Fin m → Fin n) (inj : ∀ a b, f a = f b → a = b)
    (extra : Fin n) (miss : ∀ a, f a ≠ extra) : m < n := by
  have nd : ((List.finRange m).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange m).imp fun {a b} h eq => h (inj a b eq)
  have more : (extra :: (List.finRange m).map f).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun h => by
      obtain ⟨a,_,eq⟩ := List.mem_map.mp h
      exact miss a eq,nd⟩
  have big := more.length_le_of_subset (l₂ := List.finRange n) fun _ _ => List.mem_finRange _
  simp only [List.length_cons,List.length_map,List.length_finRange] at big
  exact big

abbrev Side (v J : Nat) := Fin v → Share J

def table (j : Fin J) (a : Fin v → Bool) : Side v J :=
  fun i => ⟨fun _ => a i,j⟩

def readout (a b : Side v J) := fun i => gadget (a i) (b i)

def paired (x a : Fin v → Bool) := fun i => a i ^^ x i

theorem matchAt (j : Fin J) (x a : Fin v → Bool) :
    readout (table j a) (table j (paired x a)) = x := by
  funext i
  change (a i ^^ (a i ^^ x i)) = x i
  cases a i <;> cases x i <;> rfl

theorem cross (j : Fin J) (x a b : Fin v → Bool)
    (h : x = readout (table j a) (table j (paired x b))) : a = b := by
  funext i
  have e : x i = (a i ^^ (b i ^^ x i)) := congrFun h i
  cases ha : a i <;> cases hb : b i <;> cases hx : x i <;> simp [ha,hb,hx] at e ⊢

/-- Index the cover by all nodes, using the empty relation at internal nodes. -/
theorem bound (pos : 0 < v) (j : Fin J) (hard : ¬Refutes F (v-1))
    (R : Fin n → Side v J → Side v J → Prop)
    (cover : ∀ a b, ∃ k, R k a b)
    (rect : ∀ k a b c d, R k a b → R k c d → R k a d)
    (leaf : ∀ k, (∃ a b, R k a b) → ∃ C, ∀ a b, R k a b → FalsifiedClause F J a b C) :
    2^v < n := by
  obtain ⟨x,full⟩ := (sharp pos).mp hard
  let U (a : Fin (2^v)) := table j (bits (v := v) a)
  let W (a : Fin (2^v)) := table j (paired x (bits (v := v) a))
  have pair (a : Fin (2^v)) := cover (U a) (W a)
  let f := fun a => Classical.choose (pair a)
  have atPair (a : Fin (2^v)) : R (f a) (U a) (W a) := Classical.choose_spec (pair a)
  have same (a : Fin (2^v)) (c d) (h : R (f a) c d) : x = readout c d := by
    obtain ⟨C,hC⟩ := leaf (f a) ⟨_,_,h⟩
    have falseAt : ¬C.Holds (readout (U a) (W a)) := (hC _ _ (atPair a)).2
    unfold U W at falseAt
    rw [matchAt] at falseAt
    exact unique_false full (hC _ _ h).1 falseAt (hC _ _ h).2
  let other := fun i => !x i
  let z := fun _ : Fin v => false
  obtain ⟨k,hk⟩ := cover (table j z) (table j (paired other z))
  apply counting f _ k
  · intro a eq
    rw [← eq] at hk
    have diff := same a _ _ hk
    rw [matchAt] at diff
    have bad : x ⟨0,pos⟩ = !x ⟨0,pos⟩ := congrFun diff ⟨0,pos⟩
    cases val : x ⟨0,pos⟩ <;> simp [val] at bad
  · intro a b eq
    have second := atPair b
    rw [← eq] at second
    exact codes (cross j x (bits a) (bits b) (same a _ _ (rect _ _ _ _ _ (atPair a) second)))

#print axioms unique_false
#print axioms codes
#print axioms counting
#print axioms matchAt
#print axioms cross
#print axioms bound
end Cover153
