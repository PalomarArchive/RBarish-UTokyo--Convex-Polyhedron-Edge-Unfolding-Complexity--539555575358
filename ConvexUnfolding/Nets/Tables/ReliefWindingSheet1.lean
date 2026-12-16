module
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges1_00
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges1_01
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges1_02
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges1_03
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges1_04
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges1_05
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges1_06
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges1_07
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges1_08
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges1_09
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem edges1 (x : Nat) (hx : x<2697) : placedEdge x 1=true := by
  by_cases h0 : x<288
  · exact edgeRegion1_0 x (by omega) (by omega)
  by_cases h288 : x<576
  · exact edgeRegion1_288 x (by omega) (by omega)
  by_cases h576 : x<864
  · exact edgeRegion1_576 x (by omega) (by omega)
  by_cases h864 : x<1152
  · exact edgeRegion1_864 x (by omega) (by omega)
  by_cases h1152 : x<1440
  · exact edgeRegion1_1152 x (by omega) (by omega)
  by_cases h1440 : x<1728
  · exact edgeRegion1_1440 x (by omega) (by omega)
  by_cases h1728 : x<2016
  · exact edgeRegion1_1728 x (by omega) (by omega)
  by_cases h2016 : x<2304
  · exact edgeRegion1_2016 x (by omega) (by omega)
  by_cases h2304 : x<2592
  · exact edgeRegion1_2304 x (by omega) (by omega)
  exact edgeRegion1_2592 x (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
