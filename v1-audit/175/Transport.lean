-- Appended by replay.py after the source declarations.
variable {X X' Q Q' A A' Y : Type} [Coded X] [Coded X'] [Coded Q] [Coded Q']
  [Coded A] [Coded A'] [Coded Y]

private theorem input_eq {x : X} {x' : X'} {k : List (Q × A)} {k' : List (Q' × A')}
    (hx : enc x = enc x') (hk : k.map enc = k'.map enc) :
    encode (x, k) = encode (x', k') := by
  change (Tree.node (enc x) (Tree.ofList (k.map enc))).word =
    (Tree.node (enc x') (Tree.ofList (k'.map enc))).word
  rw [hx, hk]

theorem transfer {M : TuringMachine} {O : Q → Option A} {O' : Q' → Option A'}
    {x : X} {x' : X'} {y : Y} {k' : List (Q' × A')} {t : Nat}
    (hx : enc x = enc x')
    (answers : ∀ q' a', O' q' = some a' → ∃ q a, O q = some a ∧ enc q = enc q' ∧ enc a = enc a')
    (run : OutputsWith M O' x' y k' t) :
    ∀ k : List (Q × A), k.map enc = k'.map enc → OutputsWith M O x y k t := by
  induction run with
  | @stop known t out =>
    intro k hk
    apply OutputsWith.stop
    rw [input_eq hx hk]
    exact out
  | @ask known q' a' t t' out h _ ih =>
    intro k hk
    obtain ⟨q,a,ans,hq,ha⟩ := answers _ _ h
    refine .ask (t := t) (q := q) (a := a) ?_ ans (ih _ ?_)
    · have hquery : encode (.inl q : Q ⊕ Y) = encode (.inl q' : Q' ⊕ Y) := by
        change (Tree.node .nil (enc q)).word = (Tree.node .nil (enc q')).word
        rw [hq]
      rw [input_eq hx hk, hquery]
      exact out
    · have hpair : enc (q,a) = enc (q',a') := by
        change Tree.node (enc q) (enc a) = Tree.node (enc q') (enc a')
        rw [hq,ha]
      simp only [List.map_append, List.map_cons, List.map_nil, hpair, hk]

#print axioms transfer

variable [Coded V]

def onTrees : Node V → Node Tree
  | .terminal b => .terminal b
  | .move b l r => .move b (enc l) (enc r)

theorem transferNodes {M : TuringMachine} {O : V → Option (Node V)}
    {O' : Tree → Option (Node Tree)} {s : X} {root : V} {b : Bool} {t : Nat}
    (image : ∀ q' a', O' q' = some a' → ∃ q a, O q = some a ∧ q' = enc q ∧ a' = onTrees a)
    (run : OutputsWith M O' (s, enc root) b [] t) :
    OutputsWith M O (s, root) b [] t := by
  refine transfer (O := O) (x := (s, root)) (x' := (s, enc root)) rfl ?_ run [] rfl
  intro q' a' h
  obtain ⟨q, a, ans, rfl, rfl⟩ := image _ _ h
  refine ⟨q, a, ans, rfl, ?_⟩
  cases a <;> rfl

#print axioms transferNodes
end ParityInterpolation
