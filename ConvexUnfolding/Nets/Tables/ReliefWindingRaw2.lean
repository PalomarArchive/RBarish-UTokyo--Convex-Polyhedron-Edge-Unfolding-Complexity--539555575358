module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw2Part0
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw2Part1
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw2Part2
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw2Part3
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw2Part4

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradient checks on faces 450 through 674
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem rawSheetPart2 : (List.range' 450 225).all rawCheck=true :=
  (checked_append 450 90 135
    (checked_append 450 45 45 rawGroup2_0 rawGroup2_1)
    (checked_append 540 45 90
      rawGroup2_2
      (checked_append 585 45 45 rawGroup2_3 rawGroup2_4)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
