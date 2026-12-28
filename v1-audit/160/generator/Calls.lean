noncomputable section
namespace SizeDepth.LegalCalls
open Complexity Shared

/-- A single invocation. The processor sees the width, map number and only
    the arguments of that particular map. The reply is one word. -/
def Call (M : TuringMachine) (c w tag : ℕ) {α : Type} [Coded α] (input : α) (y : Word w) : Prop :=
  (∃ t, M.Outputs (encode (w, tag, input)) (encode y) t) ∧
    M.UsesSpace (encode (w, tag, input)) ((w+1)^c)

/-- The five legal domains. No condition at width zero or on invalid
    initial lengths, and no limit on generator running time. -/
structure Implements (M : TuringMachine) (c : ℕ) (R : RAM) : Prop where
  start : ∀ w n k, Legal w n k →
    Call M c w 0 (Binary.mk n, Binary.mk k) (R.start w n k)
  read : ∀ w, 0 < w → ∀ s : Word w, Call M c w 1 s (R.readAddress s)
  next : ∀ w, 0 < w → ∀ s d : Word w, Call M c w 2 (s,d) (R.next s d)
  write : ∀ w, 0 < w → ∀ s : Word w, Call M c w 3 s (R.writeAddress s)
  data : ∀ w, 0 < w → ∀ s : Word w, Call M c w 4 s (R.writeData s)

variable {M : TuringMachine} {c : ℕ} {R : RAM}

private theorem clean_pos (a : Q) : 0 < (clean a).1 :=
  (admissible_clean a).1.trans (admissible_clean a).2.1

/-- Evaluate a legal individual query and parse the returned binary word. -/
private theorem one_answer {β : Q → Type} [∀ a, Coded (β a)] {f : ∀ a, β a}
    {g : ∀ a : Q, Word (clean a).1} {tag : ℕ} (hf : PTime enc f)
    (ok : ∀ a, Call M c (clean a).1 tag (f a) (g a)) : SpaceFun enc g := by
  have hw : PTime (enc : Q → Tree) fun a => (clean a).1 := clean_ptime.sigmaFst
  have bits : SpaceFun enc fun a => encode (g a) := by
    refine TuringMachine.spaceFun_of_outputs (M := M) (hw.pair ((PTime.const tag).pair hf)).encode
      (hw.succ.pbound.pow c) ?_ ok
    refine (((PBound.const 4).mul hw.pbound).add (.const 1)).of_le fun a => ?_
    change codeLength (g a) ≤ _
    rw [codeLength_eq]
    exact word_size (clean_pos a) (g a)
  have parse : PTime (fun a => enc (encode (g a))) g := PTime.of_encode PTree.self
  exact SpaceTree.pull parse.space id bits

/-- Combine five genuine one-output computations on the original RAM's
    legal calls. The choice of a legal fallback is fixed before any layout
    or clock is given. -/
theorem Implements.five (h : Implements M c R) :
    SpaceFun enc fun a => answers R (clean a) := by
  have info : PTime (enc : Q → Tree) fun a => (clean a).2 := clean_ptime.sigmaSnd
  have hs := info.fst
  have hd := info.snd.fst
  have start := one_answer info.snd.snd (fun a => h.start _ _ _ (admissible_clean a))
  have read := one_answer hs (fun a => h.read _ (clean_pos a) _)
  have next := one_answer (hs.pair hd) (fun a => h.next _ (clean_pos a) _ _)
  have write := one_answer hs (fun a => h.write _ (clean_pos a) _)
  have data := one_answer hs (fun a => h.data _ (clean_pos a) _)
  exact start.pair (read.pair (next.pair (write.pair data)))

theorem Implements.uniform (h : Implements M c R) : (extend R).IsUniform := by
  have raw : SpaceFun enc fun a => encode (answers R (clean a)) :=
    h.five.map (fun _ r => encode r) (PTime.encode .var)
  have hw : PTime (enc : Q → Tree) fun a => a.1 := by ptime
  have fixed : SpaceFun enc fun a : Q =>
      if a.1 = 0 then encode zeroReply else encode (answers R (clean a)) :=
    SpaceFun.map raw (fun a bs => if a.1 = 0 then encode zeroReply else bs)
      (.ite (.eq hw.weaken (.const 0)) (.const _) .var)
  exact machine (fixed.congr (answers_extend R))

end SizeDepth.LegalCalls
end
