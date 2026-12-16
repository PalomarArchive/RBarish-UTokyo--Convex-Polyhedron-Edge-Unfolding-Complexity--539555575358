module

public import ConvexUnfolding.Nets.Fibers.HSchedule

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The bad-block side reserve in the unchanged squeeze schedule

The reference row pays for the source-count powers and part of the target
dependence. The guard row supplies the coefficient bound and the remaining
target dependence.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceCut
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionI.Fib

theorem cut_default_exponent (N T H A A0 Cv Cp : Nat) (hcv : Cp≤Cv) :
    63+22*Cp+3*bitLength (1799+2*N)+(1200+2*compressionBits H+
      2*bitLength N+3*bitLength T) < 2*squeezePower (withDefaults N T H A A0 Cv (some Cp)) := by
  let p := withDefaults N T H A A0 Cv (some Cp)
  have href := (HSchedule.rows p (show p.marginLossBits=2 from rfl)).2.2.2.2
  change 65550+917+4*bitLength N+2*bitLength T+8*compressionBits H+2≤squeezePower p at href
  have hguard := every_requirement p (guardRequirement p) (by simp [requirements])
  change guardRequirement (withDefaults N T H A A0 Cv (some Cp))≤squeezePower p at hguard
  rw [default_guardRequirement] at hguard
  have htree := HSchedule.lf_le N
  change _<2*squeezePower p
  omega

#print axioms cut_default_exponent
end ConvexUnfolding.SectionJ.Development.SourceCut
