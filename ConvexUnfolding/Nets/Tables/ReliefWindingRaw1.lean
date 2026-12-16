module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw1Part0
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw1Part1
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw1Part2
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw1Part3
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw1Part4

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradient checks on faces 225 through 449
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem rawSheetPart1 : (List.range' 225 225).all rawCheck=true :=
  (checked_append 225 90 135
    (checked_append 225 45 45 rawGroup1_0 rawGroup1_1)
    (checked_append 315 45 90
      rawGroup1_2
      (checked_append 360 45 45 rawGroup1_3 rawGroup1_4)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
