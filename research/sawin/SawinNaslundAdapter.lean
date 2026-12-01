import SawinTransfer
import ChallengeZeta241

/-!
# Naslund's zeta hypothesis implies the explicit Erdős benchmark, given his conditional theorem

This interface is checked against the unmodified ChallengeZeta241.lean from
enaslund/unit-distance-bound-0.0427 at edd88c0c175ab4d18cf6115e2f6ddf3865d36b12.
The conditional sequence theorem is an explicit parameter. Only its type is
read from the challenge file. Supply its checked solution to instantiate it.
-/

open NumberField UnitDistanceSqrt241Submission

theorem SawinTransfer.from_conditional_theorem
    (naslund : type_of% @UnitDistanceSqrt241Submission.target_of_wide_zeta_bound)
    (hw : Real.log (dedekindZeta CanonicalWide.Carrier
          ((1+(1/4411:ℝ):ℝ):ℂ)).re / (8192 : ℝ) + (1/4411:ℝ)*
        ((logRD-Real.eulerMascheroniConstant-Real.log (4*Real.pi))/4-
          (logDeriv (dedekindZeta CanonicalWide.Carrier) 2).re/(8192 : ℝ)) < ceiling) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit := by
  exact sawin_of_naslund_sequence (naslund hw)

#print axioms SawinTransfer.from_conditional_theorem
