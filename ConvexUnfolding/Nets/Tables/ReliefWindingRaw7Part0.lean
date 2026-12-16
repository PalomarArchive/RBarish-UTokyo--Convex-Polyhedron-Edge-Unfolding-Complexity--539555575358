module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1575 through 1619
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1575 : (List.range' 1575 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1578 : (List.range' 1578 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1581 : (List.range' 1581 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1584 : (List.range' 1584 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1587 : (List.range' 1587 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1590 : (List.range' 1590 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1593 : (List.range' 1593 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1596 : (List.range' 1596 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1599 : (List.range' 1599 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1602 : (List.range' 1602 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1605 : (List.range' 1605 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1608 : (List.range' 1608 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1611 : (List.range' 1611 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1614 : (List.range' 1614 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1617 : (List.range' 1617 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup7_0 : (List.range' 1575 45).all rawCheck=true :=
  (checked_append 1575 21 24
    (checked_append 1575 9 12
      (checked_append 1575 3 6
        rawPart1575
        (checked_append 1578 3 3 rawPart1578 rawPart1581))
      (checked_append 1584 6 6
        (checked_append 1584 3 3 rawPart1584 rawPart1587)
        (checked_append 1590 3 3 rawPart1590 rawPart1593)))
    (checked_append 1596 12 12
      (checked_append 1596 6 6
        (checked_append 1596 3 3 rawPart1596 rawPart1599)
        (checked_append 1602 3 3 rawPart1602 rawPart1605))
      (checked_append 1608 6 6
        (checked_append 1608 3 3 rawPart1608 rawPart1611)
        (checked_append 1614 3 3 rawPart1614 rawPart1617))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
