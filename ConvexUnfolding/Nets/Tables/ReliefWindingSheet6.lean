module
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges6_00
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges6_01
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges6_02
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges6_03
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges6_04
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges6_05
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges6_06
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges6_07
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges6_08
public import ConvexUnfolding.Nets.Tables.ReliefWindingEdges6_09
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem edges6 (x : Nat) (hx : x<2697) : placedEdge x 6=true := by
  by_cases h0 : x<288
  · exact edgeRegion6_0 x (by omega) (by omega)
  by_cases h288 : x<576
  · exact edgeRegion6_288 x (by omega) (by omega)
  by_cases h576 : x<864
  · exact edgeRegion6_576 x (by omega) (by omega)
  by_cases h864 : x<1152
  · exact edgeRegion6_864 x (by omega) (by omega)
  by_cases h1152 : x<1440
  · exact edgeRegion6_1152 x (by omega) (by omega)
  by_cases h1440 : x<1728
  · exact edgeRegion6_1440 x (by omega) (by omega)
  by_cases h1728 : x<2016
  · exact edgeRegion6_1728 x (by omega) (by omega)
  by_cases h2016 : x<2304
  · exact edgeRegion6_2016 x (by omega) (by omega)
  by_cases h2304 : x<2592
  · exact edgeRegion6_2304 x (by omega) (by omega)
  exact edgeRegion6_2592 x (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
