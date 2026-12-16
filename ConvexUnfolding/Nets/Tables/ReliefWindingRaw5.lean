module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw5Part0
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw5Part1
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw5Part2
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw5Part3
public import ConvexUnfolding.Nets.Tables.ReliefWindingRaw5Part4

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradient checks on faces 1125 through 1349
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem rawSheetPart5 : (List.range' 1125 225).all rawCheck=true :=
  (checked_append 1125 90 135
    (checked_append 1125 45 45 rawGroup5_0 rawGroup5_1)
    (checked_append 1215 45 90
      rawGroup5_2
      (checked_append 1260 45 45 rawGroup5_3 rawGroup5_4)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
