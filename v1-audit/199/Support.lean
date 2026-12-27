import Std

/-!
For a product of finite supports, changing one value in each null coordinate
to a fixed supported value works simultaneously for every set of free
coordinates. Everything below is set-theoretic. The full probability-space
argument in README.md additionally uses approximation and integration.
-/
namespace Support
variable {I V : Type} {X : I → Type}
abbrev Input (X : I → Type) := (i : I) → X i

def supported (S : ∀ i, X i → Prop) (x : Input X) : Prop :=
  ∀ i, S i (x i)

def agrees (Q : I → Prop) (x y : Input X) : Prop :=
  ∀ i, ¬ Q i → x i = y i

def reaches (Q : I → Prop) (f : Input X → V) (b : V) (x : Input X) : Prop :=
  ∃ y, agrees Q x y ∧ f y = b

def positive (S : ∀ i, X i → Prop) (Q : I → Prop)
    (f : Input X → V) (b : V) (x : Input X) : Prop :=
  ∃ y, supported S y ∧ agrees Q x y ∧ f y = b

theorem simultaneous (S : ∀ i, X i → Prop) (inhabited : ∀ i, ∃ z, S i z)
    (f : Input X → V) :
    ∃ g : Input X → V, (∀ x, supported S x → g x = f x) ∧
      ∀ Q b x, supported S x →
        (reaches Q g b x ↔ positive S Q f b x) ∧
        ∀ h : Input X → V, (∀ y, supported S y → h y = f y) →
          reaches Q g b x → reaches Q h b x := by
  classical
  let r (i : I) (a : X i) := if S i a then a else Classical.choose (inhabited i)
  let R (x : Input X) : Input X := fun i => r i (x i)
  have fixes (x : Input X) (hx : supported S x) : R x = x := by
    funext i
    exact ite_eq_left (hx i)
  have image (x : Input X) : supported S (R x) := by
    intro i
    change S i (if S i (x i) then x i else Classical.choose (inhabited i))
    split
    · assumption
    · exact Classical.choose_spec (inhabited i)
  refine ⟨fun x => f (R x), fun x hx => congrArg f (fixes x hx), ?_⟩
  intro Q b x hx
  have forward : reaches Q (fun y => f (R y)) b x → positive S Q f b x := by
    rintro ⟨y, same, value⟩
    refine ⟨R y, image y, ?_, value⟩
    intro i hi
    exact (congrFun (fixes x hx) i).symm.trans (congrArg (r i) (same i hi))
  refine ⟨⟨forward, ?_⟩, ?_⟩
  · rintro ⟨y, hy, same, value⟩
    exact ⟨y, same, (congrArg f (fixes y hy)).trans value⟩
  · intro h hh yes
    obtain ⟨y, hy, same, value⟩ := forward yes
    exact ⟨y, same, (hh y hy).trans value⟩

#print axioms simultaneous
end Support
