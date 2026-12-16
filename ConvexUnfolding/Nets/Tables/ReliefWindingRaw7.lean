module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw7Part0
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw7Part1
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw7Part2
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw7Part3
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw7Part4

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradient checks on faces 1575 through 1796
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem rawSheetPart7 : (List.range' 1575 222).all rawCheck=true :=
  (checked_append 1575 90 132
    (checked_append 1575 45 45 rawGroup7_0 rawGroup7_1)
    (checked_append 1665 45 87
      rawGroup7_2
      (checked_append 1710 45 42 rawGroup7_3 rawGroup7_4)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
