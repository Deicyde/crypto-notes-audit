import Std
import Shared.ProofSystems.ParityResolution.Basic

/-! The relabeling here is between different types. Only the names used in
the output formula need a left inverse. A proof can mention other names. -/
namespace Names174
open ProofSystems
variable {A B V : Type}

def literal (f : A → B) (l : Literal A) : Literal B := (f l.1, l.2)
def rename (f : A → B) (F : CNF A) : CNF B := F.map (List.map (literal f))
def vars (F : CNF A) := F.flatten.map Prod.fst

theorem size_rename (f : A → B) (F : CNF A) : (rename f F).size = F.size := by
  simp [CNF.size,rename,Function.comp_def]

theorem sat_pull (f : A → B) (F : CNF A) :
    (rename f F).Satisfiable → F.Satisfiable := by
  rintro ⟨x,h⟩
  refine ⟨x ∘ f, fun C hc => ?_⟩
  obtain ⟨l,hl,eq⟩ := h _ (List.mem_map_of_mem hc)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  exact ⟨a,ha,eq⟩

theorem res_push (f : A → B) {F R : CNF A} (r : Resolution.Refutation F R) :
    ∃ T, Resolution.Refutation (rename f F) T ∧ T.length = R.length := by
  let line := List.map (literal f)
  refine ⟨R.map line,⟨r.1.map line ?_,List.mem_map_of_mem r.2⟩,List.length_map _⟩
  intro ps C step
  refine ⟨ps.map line,?_,.refl _⟩
  cases step with
  | clause h sub => exact .clause (List.mem_map_of_mem h) (List.map_subset _ sub)
  | weaken sub => exact .weaken (List.map_subset _ sub)
  | resolve v left right =>
    exact .resolve (f v) (List.map_subset (literal f) left) (List.map_subset (literal f) right)

def linear (f : A → B) (C : LinearClause A) : LinearClause B :=
  C.map fun e => (e.1.map f,e.2)

theorem parity_pull (f : A → B) (x : B → Bool) (vs : List A) :
    parity x (vs.map f) = parity (x ∘ f) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [parity,ih]

theorem holds_pull (f : A → B) (C : LinearClause A) (x : B → Bool) :
    (linear f C).Holds x ↔ C.Holds (x ∘ f) := by
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact ⟨a,ha,(parity_pull f x a.1).symm.trans h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,List.mem_map_of_mem ha,(parity_pull f x a.1).trans h⟩

theorem parity_push (f : A → B) {F : CNF A} {R : List (LinearClause A)}
    (r : ParityResolution.Refutation F.toLinear R) :
    ∃ T, ParityResolution.Refutation (rename f F).toLinear T ∧ T.length = R.length := by
  refine ⟨R.map (linear f),⟨r.1.map (linear f) ?_, List.mem_map_of_mem r.2⟩,List.length_map _⟩
  intro ps C step
  refine ⟨ps.map (linear f),?_,.refl _⟩
  cases step with
  | clause h =>
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h
    refine .clause (List.mem_map.mpr ⟨D.map (literal f),List.mem_map_of_mem hD,?_⟩)
    simp [linear,Clause.toLinear,literal,Function.comp_def]
  | implied h => exact .implied fun x => by simpa only [holds_pull] using h (x ∘ f)

/-- The two predicates on sizes may be the real-valued bounds of 11.7. -/
def Contract (F : CNF A) (G : CNF B) (easy hard : Nat → Nat → Prop) : Prop :=
  F.size ≤ G.size ∧ ¬G.Satisfiable ∧
  (F.Satisfiable → ∃ R, Resolution.Refutation G R ∧ easy G.size R.length) ∧
  (¬F.Satisfiable → ∀ R, ParityResolution.Refutation G.toLinear R → hard G.size R.length)

theorem preserve {F : CNF V} {G : CNF A} {easy hard : Nat → Nat → Prop}
    (h : Contract F G easy hard) (f : A → B) (g : B → A)
    (back : ∀ a ∈ vars G, g (f a) = a) : Contract F (rename f G) easy hard := by
  have inv : rename g (rename f G) = G := by
    unfold rename
    rw [List.map_map]
    conv => rhs; rw [← List.map_id G]
    refine List.map_congr_left fun C hc => ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [List.map_map]
    conv => rhs; rw [← List.map_id C]
    refine List.map_congr_left fun l hl => ?_
    exact Prod.ext (back _ (List.mem_map_of_mem (List.mem_flatten_of_mem hc hl))) rfl
  obtain ⟨le,unsat,short,long⟩ := h
  refine ⟨by rwa [size_rename],fun sat => unsat (sat_pull f _ sat),?_,?_⟩
  · intro sat
    obtain ⟨R,r,e⟩ := short sat
    obtain ⟨T,t,eq⟩ := res_push f r
    exact ⟨T,t,by rwa [size_rename,eq]⟩
  · intro no R r
    obtain ⟨T,t,eq⟩ := parity_push g r
    rw [inv] at t
    rw [size_rename,← eq]
    exact long no _ t

def lookup [DecidableEq A] (z : B) : List A → List B → A → B
  | a :: xs, b :: ys, x => if x=a then b else lookup z xs ys x
  | _, _, _ => z

theorem aligned [DecidableEq A] [DecidableEq B] (a : A) (b : B)
    (xs : List A) (ys : List B) (length : xs.length = ys.length)
    (distinct : ys.Nodup) (x : A) (mem : x ∈ xs) :
    lookup b xs ys x ∈ ys ∧ lookup a ys xs (lookup b xs ys x) = x := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons u xs ih =>
    cases ys with
    | nil => simp at length
    | cons v ys =>
      rw [List.nodup_cons] at distinct
      by_cases eq : x=u
      · simp [lookup,eq]
      · obtain ⟨used,back⟩ := ih ys (by simpa using length) distinct.2 (by simpa [eq] using mem)
        have ne : lookup b xs ys x ≠ v := fun e => distinct.1 (e ▸ used)
        simp [lookup,eq,ne,used,back]

theorem use_supply [DecidableEq A] [DecidableEq B] {F : CNF V} {G : CNF A}
    {easy hard : Nat → Nat → Prop} (h : Contract F G easy hard)
    (a : A) (b : B) (ys : List B) (size : (vars G).length = ys.length) (fresh : ys.Nodup) :
    let H := rename (lookup b (vars G) ys) G
    Contract F H easy hard ∧ vars H ⊆ ys := by
  have pairs := aligned a b _ _ size fresh
  refine ⟨preserve h _ (lookup a ys (vars G)) (fun x hx => (pairs x hx).2),?_⟩
  intro y mem
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
  obtain ⟨D,hD,hl⟩ := List.mem_flatten.mp hl
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hD
  obtain ⟨l0,hl0,rfl⟩ := List.mem_map.mp hl
  exact (pairs _ (List.mem_map_of_mem (List.mem_flatten_of_mem hC hl0))).1

end Names174

#print axioms Names174.size_rename
#print axioms Names174.sat_pull
#print axioms Names174.res_push
#print axioms Names174.parity_pull
#print axioms Names174.holds_pull
#print axioms Names174.parity_push
#print axioms Names174.preserve
#print axioms Names174.aligned
#print axioms Names174.use_supply
