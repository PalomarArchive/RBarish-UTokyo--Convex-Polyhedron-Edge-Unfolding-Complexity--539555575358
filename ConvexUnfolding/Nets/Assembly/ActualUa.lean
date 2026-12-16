module
public import ConvexUnfolding.Nets.TheoremT.ExteriorZRejectionOrZero

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The forward weak-exterior implication for the concrete assembly programs
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Assembly
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface

theorem ua_of_no_zero_row (hZ : ∀ x src, BinarySource.parse x=some src → Ext.NoZeroRow x) :
    SectionI.Fib.UaForwardSpec mesh weakExterior :=
  SectionJ.Fib.uaForward_concrete (SectionK.ExteriorSAT.paid_rejection_of_nonzero_rows hZ)

#print axioms ua_of_no_zero_row
end ConvexUnfolding.SectionJ.Assembly
