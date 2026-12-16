module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1530 through 1574
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1530 : (List.range' 1530 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1533 : (List.range' 1533 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1536 : (List.range' 1536 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1539 : (List.range' 1539 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1542 : (List.range' 1542 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1545 : (List.range' 1545 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1548 : (List.range' 1548 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1551 : (List.range' 1551 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1554 : (List.range' 1554 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1557 : (List.range' 1557 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1560 : (List.range' 1560 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1563 : (List.range' 1563 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1566 : (List.range' 1566 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1569 : (List.range' 1569 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1572 : (List.range' 1572 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup6_4 : (List.range' 1530 45).all rawCheck=true :=
  (checked_append 1530 21 24
    (checked_append 1530 9 12
      (checked_append 1530 3 6
        rawPart1530
        (checked_append 1533 3 3 rawPart1533 rawPart1536))
      (checked_append 1539 6 6
        (checked_append 1539 3 3 rawPart1539 rawPart1542)
        (checked_append 1545 3 3 rawPart1545 rawPart1548)))
    (checked_append 1551 12 12
      (checked_append 1551 6 6
        (checked_append 1551 3 3 rawPart1551 rawPart1554)
        (checked_append 1557 3 3 rawPart1557 rawPart1560))
      (checked_append 1563 6 6
        (checked_append 1563 3 3 rawPart1563 rawPart1566)
        (checked_append 1569 3 3 rawPart1569 rawPart1572))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
