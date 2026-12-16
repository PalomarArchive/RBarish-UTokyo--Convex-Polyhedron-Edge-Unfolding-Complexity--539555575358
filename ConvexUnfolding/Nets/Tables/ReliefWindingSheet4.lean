module
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges4_00
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges4_01
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges4_02
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges4_03
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges4_04
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges4_05
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges4_06
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges4_07
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges4_08
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges4_09
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem edges4 (x : Nat) (hx : x<2697) : placedEdge x 4=true := by
  by_cases h0 : x<288
  · exact edgeRegion4_0 x (by omega) (by omega)
  by_cases h288 : x<576
  · exact edgeRegion4_288 x (by omega) (by omega)
  by_cases h576 : x<864
  · exact edgeRegion4_576 x (by omega) (by omega)
  by_cases h864 : x<1152
  · exact edgeRegion4_864 x (by omega) (by omega)
  by_cases h1152 : x<1440
  · exact edgeRegion4_1152 x (by omega) (by omega)
  by_cases h1440 : x<1728
  · exact edgeRegion4_1440 x (by omega) (by omega)
  by_cases h1728 : x<2016
  · exact edgeRegion4_1728 x (by omega) (by omega)
  by_cases h2016 : x<2304
  · exact edgeRegion4_2016 x (by omega) (by omega)
  by_cases h2304 : x<2592
  · exact edgeRegion4_2304 x (by omega) (by omega)
  exact edgeRegion4_2592 x (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
