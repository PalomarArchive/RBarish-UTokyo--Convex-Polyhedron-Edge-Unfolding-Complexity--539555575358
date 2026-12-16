module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1620 through 1664
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1620 : (List.range' 1620 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1623 : (List.range' 1623 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1626 : (List.range' 1626 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1629 : (List.range' 1629 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1632 : (List.range' 1632 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1635 : (List.range' 1635 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1638 : (List.range' 1638 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1641 : (List.range' 1641 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1644 : (List.range' 1644 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1647 : (List.range' 1647 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1650 : (List.range' 1650 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1653 : (List.range' 1653 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1656 : (List.range' 1656 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1659 : (List.range' 1659 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1662 : (List.range' 1662 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup7_1 : (List.range' 1620 45).all rawCheck=true :=
  (checked_append 1620 21 24
    (checked_append 1620 9 12
      (checked_append 1620 3 6
        rawPart1620
        (checked_append 1623 3 3 rawPart1623 rawPart1626))
      (checked_append 1629 6 6
        (checked_append 1629 3 3 rawPart1629 rawPart1632)
        (checked_append 1635 3 3 rawPart1635 rawPart1638)))
    (checked_append 1641 12 12
      (checked_append 1641 6 6
        (checked_append 1641 3 3 rawPart1641 rawPart1644)
        (checked_append 1647 3 3 rawPart1647 rawPart1650))
      (checked_append 1653 6 6
        (checked_append 1653 3 3 rawPart1653 rawPart1656)
        (checked_append 1659 3 3 rawPart1659 rawPart1662))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
