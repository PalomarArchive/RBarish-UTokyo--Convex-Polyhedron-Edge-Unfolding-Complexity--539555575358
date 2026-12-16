module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw3Part0
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw3Part1
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw3Part2
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw3Part3
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw3Part4

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradient checks on faces 675 through 899
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem rawSheetPart3 : (List.range' 675 225).all rawCheck=true :=
  (checked_append 675 90 135
    (checked_append 675 45 45 rawGroup3_0 rawGroup3_1)
    (checked_append 765 45 90
      rawGroup3_2
      (checked_append 810 45 45 rawGroup3_3 rawGroup3_4)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
