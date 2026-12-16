module
public import ConvexUnfolding.Nets.Tables.H1ActualGuard
public import ConvexUnfolding.Nets.Tables.InverseAfterGuards

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The inverse conditions on the concrete registered mesh

Every accepted mask disconnects each guard. Saturation supplies the
partial decoder, which fixes the owner cuts before the baseline test.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Assembly
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface

theorem accepted_mask_inverse : Fib.DecodedSpec Labels.mesh ∧ H2aSpec Labels.mesh ∧ H2bSpec Labels.mesh :=
  SectionK.RootMass.inverse_after_guards
    (fun x src hx m _ hc j hj => Registered.h1_actual_guard x src hx m hc j hj)

#print axioms accepted_mask_inverse
end ConvexUnfolding.SectionJ.Assembly
