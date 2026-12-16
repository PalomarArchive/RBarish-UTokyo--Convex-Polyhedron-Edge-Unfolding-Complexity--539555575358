module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw4Part0
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw4Part1
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw4Part2
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw4Part3
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw4Part4

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradient checks on faces 900 through 1124
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem rawSheetPart4 : (List.range' 900 225).all rawCheck=true :=
  (checked_append 900 90 135
    (checked_append 900 45 45 rawGroup4_0 rawGroup4_1)
    (checked_append 990 45 90
      rawGroup4_2
      (checked_append 1035 45 45 rawGroup4_3 rawGroup4_4)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
