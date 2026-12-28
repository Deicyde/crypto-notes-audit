import Std

/-! An orientation lemma for finite multigraphs, including loops.
The input list fixes a reference direction for each edge occurrence.
The output list has exactly the same projection, with a sign at every position.
Contract two incident edges into one, balancing their common endpoint, or
remove an isolated edge. Both operations strictly shorten the list. -/

namespace Edge180.Balance

variable {V : Type} [DecidableEq V]

abbrev Marked (V : Type) := (V × V) × Bool

def sgn (b : Bool) : Int := if b then 1 else -1

theorem unit (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> decide

def hit (x a : V) : Nat := if x = a then 1 else 0

def degree (x : V) : List (V × V) → Nat
  | [] => 0
  | e :: es => hit x e.1 + hit x e.2 + degree x es

def amount (x : V) (e : Marked V) : Int :=
  sgn e.2 * ((hit x e.1.1 : Int) - hit x e.1.2)

def net (x : V) : List (Marked V) → Int
  | [] => 0
  | e :: es => amount x e + net x es

theorem net_append (x : V) (s t : List (Marked V)) :
    net x (s ++ t) = net x s + net x t := by
  induction s with
  | nil => simp [net]
  | cons e s ih => simp [net, ih, Int.add_assoc]

theorem parity (x : V) (s : List (Marked V)) :
    net x s % 2 = (degree x (s.map Prod.fst) : Int) % 2 := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨p, b⟩ := e
    cases b <;> simp [net, amount, degree, sgn] <;> omega

def meet (e f : V × V) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

/-- The replacement edge represents the two old edges with exactly the same
signed incidence vector. No distinctness assumption is made on the endpoints. -/
theorem replace_pair {e f : V × V} (h : meet e f) :
    ∃ g : V × V, ∀ b : Bool, ∃ u v : Bool, ∀ x : V,
      amount x (e, u) + amount x (f, v) = amount x (g, b) := by
  obtain ⟨a,d⟩ := e
  obtain ⟨c,t⟩ := f
  change a = c ∨ a = t ∨ d = c ∨ d = t at h
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨(d,t), fun b => ⟨!b,b,?_⟩⟩
    intro x
    cases b <;> simp [amount, sgn] <;> omega
  · refine ⟨(c,d), fun b => ⟨b,b,?_⟩⟩
    intro x
    cases b <;> simp [amount, sgn] <;> omega
  · refine ⟨(a,t), fun b => ⟨b,b,?_⟩⟩
    intro x
    cases b <;> simp [amount, sgn] <;> omega
  · refine ⟨(a,c), fun b => ⟨b,!b,?_⟩⟩
    intro x
    cases b <;> simp [amount, sgn] <;> omega

theorem off_support (x : V) (s : List (Marked V))
    (h : ∀ f ∈ s.map Prod.fst, x ≠ f.1 ∧ x ≠ f.2) : net x s = 0 := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have pair := h e.1 (by simp)
    have tail := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    simp [net, tail, amount, hit, pair.1, pair.2]

def Bounded (s : List (Marked V)) : Prop :=
  ∀ x, -1 ≤ net x s ∧ net x s ≤ 1

theorem add_isolated (e : V × V) (s : List (Marked V)) (hs : Bounded s)
    (h : ¬ ∃ f ∈ s.map Prod.fst, meet e f) : Bounded ((e,true) :: s) := by
  intro x
  by_cases he : x = e.1 ∨ x = e.2
  · have z : net x s = 0 := by
      apply off_support
      intro f hf
      have hn : ¬ meet e f := fun h' => h ⟨f,hf,h'⟩
      unfold meet at hn
      rcases he with rfl | rfl <;> exact ⟨fun h' => hn (by simp [h']), fun h' => hn (by simp [h'])⟩
    simp only [net, z, amount, hit, sgn, ite_true, Int.one_mul]
    split <;> split <;> decide
  · have h1 : x ≠ e.1 := fun h' => he (.inl h')
    have h2 : x ≠ e.2 := fun h' => he (.inr h')
    simpa [net, amount, hit, h1, h2] using hs x

theorem bounded_signing (es : List (V × V)) :
    ∃ s : List (Marked V), s.map Prod.fst = es ∧ Bounded s := by
  match es with
  | [] => exact ⟨[],rfl,fun _ => by simp [net]⟩
  | e :: tail =>
    by_cases h : ∃ f ∈ tail, meet e f
    · obtain ⟨f,hf,close⟩ := h
      obtain ⟨p,q,heq⟩ := List.append_of_mem hf
      obtain ⟨g,join⟩ := replace_pair close
      obtain ⟨s,proj,bd⟩ := bounded_signing (g :: (p ++ q))
      obtain ⟨⟨g',b⟩,t,rfl,hg,ht⟩ := List.map_eq_cons_iff.mp proj
      change g' = g at hg
      subst g'
      obtain ⟨l,r,rfl,hl,hr⟩ := List.map_eq_append_iff.mp ht
      obtain ⟨u,v,hpair⟩ := join b
      refine ⟨(e,u) :: (l ++ (f,v) :: r), by simp [hl,hr,heq], ?_⟩
      intro x
      have h1 := bd x
      have h2 := hpair x
      simp only [net, net_append] at h1 ⊢
      omega
    · obtain ⟨s,proj,bd⟩ := bounded_signing tail
      refine ⟨(e,true) :: s, by simp [proj], add_isolated e s bd ?_⟩
      rwa [proj]
termination_by es.length
decreasing_by
  · rw [heq]
    simp
  · simp

/-- Simultaneously at every vertex the absolute net flow is exactly the
degree modulo two. A loop contributes twice to the degree and zero to net. -/
theorem balanced (es : List (V × V)) :
    ∃ s : List (Marked V), s.map Prod.fst = es ∧
      (∀ e ∈ s, sgn e.2 = 1 ∨ sgn e.2 = -1) ∧
      ∀ x : V, (net x s).natAbs = degree x es % 2 := by
  obtain ⟨s,proj,bd⟩ := bounded_signing es
  refine ⟨s,proj,fun e _ => unit e.2,?_⟩
  intro x
  have hm := parity x s
  rw [proj] at hm
  have hb := bd x
  omega

#print axioms unit
#print axioms net_append
#print axioms parity
#print axioms replace_pair
#print axioms off_support
#print axioms add_isolated
#print axioms bounded_signing
#print axioms balanced

end Edge180.Balance
