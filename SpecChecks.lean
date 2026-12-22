import Standards.Rfc9846
import Standards.Rfc7516

/- Regression checks against commit a9d52cd52f439085d5bcb306a8c318cd258878e9.
   Compile with Lean 4.34.1 and note 14's compiled Standards library on LEAN_PATH.
   No change to the original library is needed. -/
namespace SpecReview
open Standards.Rfc9846

def cancel (level : AlertLevel) : Alert := ⟨level, .user_canceled⟩

/-- All byte values meet the two modeled sender conditions for user_canceled. -/
theorem every_level_passes (level : AlertLevel) :
    PermittedLevel (cancel level) ∧ PermittedAlert (cancel level) := by
  unfold PermittedLevel PermittedAlert
  exact ⟨⟨fun h => False.elim ((by decide : ¬ (cancel 0).isError) h),
           fun h => False.elim ((by decide : AlertDescription.user_canceled ≠ AlertDescription.close_notify) h)⟩,
         (by decide : AlertDescription.user_canceled ∉ reservedAlerts)⟩

theorem outside_enum :
    PermittedLevel (cancel 0) ∧ PermittedAlert (cancel 0) ∧
    (cancel 0).level ≠ .warning ∧ (cancel 0).level ≠ .fatal ∧
    PermittedClosure [cancel 0, ⟨.warning, .close_notify⟩] := by
  refine ⟨(every_level_passes 0).1, (every_level_passes 0).2, by decide, by decide, ?_⟩
  exact ⟨by decide, ⟨⟨.warning, .close_notify⟩, by simp, .inl rfl⟩⟩

/-- Optional sender restriction if the model enforces enum membership. RFC interpretation is separate. -/
def correctedLevel (a : Alert) : Prop :=
  (a.level = .warning ∨ a.level = .fatal) ∧ PermittedLevel a

theorem repaired_cancel (level : AlertLevel) :
    correctedLevel (cancel level) ↔ level = .warning ∨ level = .fatal :=
  ⟨fun h => h.1, fun h => ⟨h, (every_level_passes level).1⟩⟩

open Standards.Rfc7515 Standards.Rfc7516
/- These objects test only serialization. No signing or decryption is performed.
   The general representation relations in Theorems.Rfc7515 and Theorems.Rfc7516
   require literal equality with the canonical JSON object. -/
def extra (obj : Object) : Object := ("example", .integer 1) :: obj

/-- Reversing the two outer fields preserves the reader result for every general JWS. -/
theorem jws_reordered (j : JWS) :
    JWS.ofGeneral j.general.reverse = JWS.ofGeneral j.general ∧
    j.general.reverse ≠ j.general := by
  refine ⟨rfl, fun h => ?_⟩
  have e : ("signatures" : String) = "payload" := congrArg (fun o : Object => o.names.headD "") h
  exact (by decide : ("signatures" : String) ≠ "payload") e

/-- An unrecognized outer field leaves the JWS reader result unchanged for any input. -/
theorem jws_extended (o : Object) :
    JWS.ofGeneral (extra o) = JWS.ofGeneral o ∧ extra o ≠ o := by
  refine ⟨rfl, fun h => ?_⟩
  have e : o.length + 1 = o.length := congrArg List.length h
  exact Nat.succ_ne_self _ e

/-- The corresponding JWE property, again for arbitrary outer objects. -/
theorem jwe_extended (o : Object) :
    JWE.ofGeneral (extra o) = JWE.ofGeneral o ∧ extra o ≠ o := by
  refine ⟨rfl, fun h => ?_⟩
  have e : o.length + 1 = o.length := congrArg List.length h
  exact Nat.succ_ne_self _ e

#print axioms every_level_passes
#print axioms outside_enum
#print axioms repaired_cancel
#print axioms jws_reordered
#print axioms jws_extended
#print axioms jwe_extended
end SpecReview
