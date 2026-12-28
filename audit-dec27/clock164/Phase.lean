noncomputable section
namespace Clock164

variable {ι Q C : Type}

/-- A sampled transition to the next input read, with its word count.
A missing query means there is no admissible next read in this segment. -/
structure Round (ι Q C : Type) where
  ask : Q → Option (ι × (Bit → Q) × ℕ)
  rotate : ℕ → C → C

abbrev State (Q C : Type) := Option (Q × C)

variable [Inhabited ι]

def before (r : Round ι Q C) : Layer ι (State Q C) where
  query
    | none => default
    | some (q,_) => match r.ask q with
      | some (i,_,_) => i
      | none => default
  next s b := match s with
    | none => none
    | some (q,c) => match r.ask q with
      | none => none
      | some (_,edge,t) => some (edge b, r.rotate t c)

def after (l : Layer ι Q) : Layer ι (State Q C) where
  query
    | none => default
    | some (q,_) => l.query q
  next s b := s.map fun z => (l.next z.1 b,z.2)

omit [Inhabited ι] in
/-- The uncompiled trace retains the full list of delays. -/
def trace (x : ι → Bit) : List (Round ι Q C) → Q → Option (Q × List ℕ)
  | [], q => some (q,[])
  | r :: rs, q => do
    let (i,edge,t) ← r.ask q
    let (u,ts) ← trace x rs (edge (x i))
    pure (u,t :: ts)

def turn : List (Round ι Q C) → List ℕ → C → C
  | r :: rs, t :: ts, c => turn rs ts (r.rotate t c)
  | _, _, c => c

omit [Inhabited ι] in
theorem trace_length (x : ι → Bit) (rs : List (Round ι Q C)) (q u : Q) (ts : List ℕ)
    (h : trace x rs q = some (u,ts)) : ts.length = rs.length := by
  induction rs generalizing q ts with
  | nil => simp [trace] at h; simp [h.2]
  | cons r rs ih =>
    cases e : r.ask q with
    | none => simp [trace,e] at h
    | some v =>
      obtain ⟨i,f,d⟩ := v
      cases g : trace x rs (f (x i)) with
      | none => simp [trace,e,g] at h
      | some y =>
        obtain ⟨a,l⟩ := y
        simp [trace,e,g] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [ih _ _ g]

theorem missing (x : ι → Bit) (rs : List (Round ι Q C)) :
    run (rs.map before) x none = none := by
  induction rs <;> simp_all [run,before]

theorem pre_eval (x : ι → Bit) (rs : List (Round ι Q C)) (q : Q) (c : C) :
    run (rs.map before) x (some (q,c)) =
      (trace x rs q).map (fun z => (z.1,turn rs z.2 c)) := by
  induction rs generalizing q c with
  | nil => rfl
  | cons r rs ih =>
    cases e : r.ask q with
    | none => simp [run,before,e,trace,missing]
    | some v =>
      obtain ⟨i,f,d⟩ := v
      simp only [List.map_cons,run,before,e]
      rw [ih]
      cases g : trace x rs (f (x i)) <;> simp [trace,e,g,turn]

theorem post_eval (x : ι → Bit) (ls : List (Layer ι Q)) (s : State Q C) :
    run (ls.map after) x s = s.map fun z => (run ls x z.1,z.2) := by
  induction ls generalizing s with
  | nil => cases s <;> rfl
  | cons a ls ih => cases s <;> simp [run,after,ih]

/-- A state change before a list of queries costs no extra query. For
an empty list the change is made at the output instead. -/
def splice {V : Type} (g : V → V) : List (Layer ι V) → List (Layer ι V)
  | [] => []
  | l :: ls => ⟨l.query ∘ g, l.next ∘ g⟩ :: ls

def done {V : Type} (g : V → V) : List (Layer ι V) → V → V
  | [] => g
  | _ :: _ => id

omit [Inhabited ι] in
theorem splice_eval {V : Type} (x : ι → Bit) (g : V → V) (s : V) (ls : List (Layer ι V)) :
    done g ls (run (splice g ls) x s) = run ls x (g s) := by cases ls <;> rfl

omit [Inhabited ι] in
theorem concatenate {V : Type} (x : ι → Bit) (f g : List (Layer ι V)) (s : V) :
    run (f ++ g) x s = run g x (run f x s) := by
  induction f generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

omit [Inhabited ι] in
theorem pack {V : Type} [Fintype V] (s : V) (ls : List (Layer ι V)) (out : V → Bit) :
    ∃ P : Program ι, P.width = Fintype.card V ∧ P.layers.length = ls.length ∧
      ∀ x, P.eval x = out (run ls x s) := by
  let e := Fintype.equivFin V
  let lift : Layer ι V → Layer ι (Fin (Fintype.card V)) := fun l =>
    ⟨l.query ∘ e.symm, fun v b => e (l.next (e.symm v) b)⟩
  refine ⟨⟨_,e s,ls.map lift,out ∘ e.symm⟩,rfl,List.length_map lift,fun x => ?_⟩
  have sim : run (ls.map lift) x (e s) = e (run ls x s) := by
    induction ls generalizing s with
    | nil => rfl
    | cons _ _ ih => simp [run,lift,ih]
  change out (e.symm (run (ls.map lift) x (e s))) = _
  rw [sim,e.symm_apply_apply]

variable [DecidableEq Q]

def switch (u v : Q) (s : State Q C) : State Q C :=
  match s with
  | none => none
  | some (a,c) => if a = u then some (v,c) else none

/-- The delay-dependent phase is computed using just the machine state,
the phase and one extra sink, never testing the total delay. -/
theorem compile [Fintype Q] [Fintype C] (q u v : Q) (c : C)
    (rs : List (Round ι Q C)) (ls : List (Layer ι Q)) (out : State Q C → Bit) :
    ∃ P : Program ι, P.width = Fintype.card Q * Fintype.card C + 1 ∧
      P.layers.length = rs.length + ls.length ∧ ∀ x,
      P.eval x = out (match trace x rs q with
        | none => none
        | some (a,ts) => if a = u then some (run ls x v, turn rs ts c) else none) := by
  let g : State Q C → State Q C := switch u v
  let ts : List (Layer ι (State Q C)) := ls.map after
  obtain ⟨P,size,length,ev⟩ := pack (some (q,c)) (rs.map before ++ splice g ts) (out ∘ done g ts)
  refine ⟨P,by simpa [State] using size,?_,fun x => ?_⟩
  · have sl : (splice g ts).length = ts.length := by cases ts <;> rfl
    rw [length,List.length_append,sl,List.length_map]
    simp [ts]
  rw [ev,concatenate,Function.comp_apply,splice_eval,pre_eval]
  unfold ts
  rw [post_eval]
  cases h : trace x rs q with
  | none => rfl
  | some y =>
    obtain ⟨a,l⟩ := y
    by_cases eq : a = u <;> simp [g,switch,eq]

#print axioms trace_length
#print axioms missing
#print axioms pre_eval
#print axioms post_eval
#print axioms splice_eval
#print axioms concatenate
#print axioms pack
#print axioms compile
end Clock164
end
end BranchingTimeSpace
