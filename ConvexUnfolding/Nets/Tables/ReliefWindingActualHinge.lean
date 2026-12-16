module
public import ConvexUnfolding.Nets.Tables.ReliefWindingHingeTransfer
public import ConvexUnfolding.Nets.Tables.ReliefWindingHinges
public import ConvexUnfolding.Nets.Tables.ReliefChosenSlope

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every decoded retained hinge has the certified winding increment
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000

theorem actual_basis_slopes {P N e s} (hP : FootprintAt P N) (hd : decode N e=true) (hs : ChartData P N e s)
    (b : Nat) (hb : b<4) (q : Nat) (hq : q<1797) :
    capG P (templateLift N (basicHeight b)) N (layoutOf P N e) q=slope (s q) q b :=
  chart_slope_exact P N e hP hd q hq (s q) (hs q hq).1 (hs q hq).2.2 b hb

theorem decoded_basis_step {P N e s} (hN : 0<N) (hP : FootprintAt P N) (hd : decode N e=true)
    (hs : ChartData P N e s) : basisStepLaw P N e s :=
  transfer_basis_steps hN hP hd hs placed_change (actual_basis_slopes hP hd hs)

#print axioms decoded_basis_step
end ConvexUnfolding.SectionK.ReliefPackets.Winding
