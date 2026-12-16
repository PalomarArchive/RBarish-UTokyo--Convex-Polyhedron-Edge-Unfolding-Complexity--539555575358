module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw6Part0
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw6Part1
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw6Part2
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw6Part3
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw6Part4

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradient checks on faces 1350 through 1574
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem rawSheetPart6 : (List.range' 1350 225).all rawCheck=true :=
  (checked_append 1350 90 135
    (checked_append 1350 45 45 rawGroup6_0 rawGroup6_1)
    (checked_append 1440 45 90
      rawGroup6_2
      (checked_append 1485 45 45 rawGroup6_3 rawGroup6_4)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
