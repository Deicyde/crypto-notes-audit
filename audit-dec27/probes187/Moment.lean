import Std

/-! Selected tests on finite spaces. No independence of the coefficients
from the sample of targets is assumed. All sums are over finite lists. -/
namespace Probes187
open Std Lean.Grind
variable {A : Type} [CommRing A] [LE A] {I Ω : Type}

def total (L : List I) (f : I → A) : A :=
  L.foldr (fun i v => f i + v) 0

structure Mean (Ω A : Type) [CommRing A] [LE A] where
  avg : (Ω → A) → A
  const : ∀ c, avg (fun _ => c) = c
  add : ∀ f g, avg (fun w => f w + g w) = avg f + avg g
  scale : ∀ c f, avg (fun w => c * f w) = c * avg f
  mono : ∀ {f g}, (∀ w, f w ≤ g w) → avg f ≤ avg g

variable (E : Mean Ω A)

theorem total_avg (L : List I) (u : I → Ω → A) :
    E.avg (fun w => total L (fun i => u i w)) = total L (fun i => E.avg (u i)) := by
  induction L with
  | nil => exact E.const 0
  | cons i L ih =>
    change E.avg (fun w => u i w + total L (fun j => u j w)) =
      E.avg (u i) + total L (fun j => E.avg (u j))
    rw [E.add, ih]

theorem orthogonal_sum (L : List I) (u : I → Ω → A) (v : Ω → A)
    (hz : ∀ i ∈ L, E.avg (fun w => v w * u i w) = 0) :
    E.avg (fun w => v w * total L (fun i => u i w)) = 0 := by
  induction L with
  | nil =>
    change E.avg (fun w => v w * 0) = 0
    have z : (fun w => v w * 0) = (fun _ => (0 : A)) := by funext w; grind
    rw [z, E.const]
  | cons i L ih =>
    have eq : (fun w => v w * total (i::L) (fun j => u j w)) =
        (fun w => v w * u i w + v w * total L (fun j => u j w)) := by
      funext w
      change v w * (u i w + total L (fun j => u j w)) = _
      grind
    rw [eq, E.add, hz i (by simp), ih (fun j hj => hz j (by simp [hj]))]
    grind

/-- In particular, distinct pair targets have zero cross terms for each
centered basis function, even for pairs sharing one endpoint. -/
theorem energy (L : List I) (u : I → Ω → A)
    (hz : L.Pairwise (fun i j => E.avg (fun w => u i w * u j w) = 0)) :
    E.avg (fun w => (total L (fun i => u i w))^2) =
      total L (fun i => E.avg (fun w => (u i w)^2)) := by
  induction L with
  | nil =>
    change E.avg (fun _ => (0:A)^2) = 0
    rw [E.const]
    grind
  | cons i L ih =>
    obtain ⟨cross, rest⟩ := List.pairwise_cons.mp hz
    have eq : (fun w => (total (i::L) (fun j => u j w))^2) =
        (fun w => (u i w)^2 + (total L (fun j => u j w))^2 +
          2 * (u i w * total L (fun j => u j w))) := by
      funext w
      change (u i w + total L (fun j => u j w))^2 = _
      grind
    rw [eq, E.add, E.add, E.scale, orthogonal_sum E L u (u i) cross, ih rest]
    change _ = E.avg (fun w => (u i w)^2) + total L (fun j => E.avg (fun w => (u j w)^2))
    grind

variable [LT A] [IsLinearOrder A] [LawfulOrderLT A] [OrderedRing A]

private theorem square_pos (t : A) : 0 ≤ t*t := by
  by_cases h : 0 ≤ t
  · have := OrderedRing.mul_le_mul_of_nonneg_right h h
    grind
  · have g : 0 ≤ -t := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_right g g
    grind

theorem young (L : List I) (a z : I → A) (t : A) :
    2*t*total L (fun i => a i * z i) ≤
      t*t*total L (fun i => (a i)^2) + total L (fun i => (z i)^2) := by
  induction L with
  | nil => change 2*t*0 ≤ t*t*0 + 0; grind
  | cons i L ih =>
    have h := square_pos (t*a i - z i)
    change 2*t*(a i*z i + total L (fun j => a j*z j)) ≤
      t*t*((a i)^2 + total L (fun j => (a j)^2)) +
      ((z i)^2 + total L (fun j => (z j)^2))
    grind

/-- The excess is the discrepancy on the selected event. Coefficients
belong to the expansion of twice its indicator minus one. -/
theorem selected (L : List I) (a z : I → Ω → A) (excess : Ω → A) (t : A)
    (unit : ∀ w, total L (fun i => (a i w)^2) ≤ 1)
    (expand : ∀ w, 2*excess w = total L (fun i => a i w * z i w)) :
    4*t*E.avg excess ≤ t*t + total L (fun i => E.avg (fun w => (z i w)^2)) := by
  have h : E.avg (fun w => 4*t*excess w) ≤
      E.avg (fun w => t*t + total L (fun i => (z i w)^2)) := by
    apply E.mono
    intro w
    have y := young L (fun i => a i w) (fun i => z i w) t
    have m := OrderedRing.mul_le_mul_of_nonneg_left (unit w) (square_pos t)
    rw [← expand w] at y
    grind
  rw [E.scale, E.add, E.const, total_avg E L (fun i w => (z i w)^2)] at h
  exact h

#print axioms total_avg
#print axioms orthogonal_sum
#print axioms energy
#print axioms young
#print axioms selected
end Probes187
