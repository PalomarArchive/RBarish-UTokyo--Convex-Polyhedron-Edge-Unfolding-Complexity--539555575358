module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw0Part0
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw0Part1
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw0Part2
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw0Part3
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw0Part4

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradient checks on faces 0 through 224
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem rawSheetPart0 : (List.range' 0 225).all rawCheck=true :=
  (checked_append 0 90 135
    (checked_append 0 45 45 rawGroup0_0 rawGroup0_1)
    (checked_append 90 45 90
      rawGroup0_2
      (checked_append 135 45 45 rawGroup0_3 rawGroup0_4)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
