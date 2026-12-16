module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1665 through 1709
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1665 : (List.range' 1665 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1668 : (List.range' 1668 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1671 : (List.range' 1671 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1674 : (List.range' 1674 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1677 : (List.range' 1677 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1680 : (List.range' 1680 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1683 : (List.range' 1683 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1686 : (List.range' 1686 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1689 : (List.range' 1689 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1692 : (List.range' 1692 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1695 : (List.range' 1695 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1698 : (List.range' 1698 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1701 : (List.range' 1701 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1704 : (List.range' 1704 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1707 : (List.range' 1707 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup7_2 : (List.range' 1665 45).all rawCheck=true :=
  (checked_append 1665 21 24
    (checked_append 1665 9 12
      (checked_append 1665 3 6
        rawPart1665
        (checked_append 1668 3 3 rawPart1668 rawPart1671))
      (checked_append 1674 6 6
        (checked_append 1674 3 3 rawPart1674 rawPart1677)
        (checked_append 1680 3 3 rawPart1680 rawPart1683)))
    (checked_append 1686 12 12
      (checked_append 1686 6 6
        (checked_append 1686 3 3 rawPart1686 rawPart1689)
        (checked_append 1692 3 3 rawPart1692 rawPart1695))
      (checked_append 1698 6 6
        (checked_append 1698 3 3 rawPart1698 rawPart1701)
        (checked_append 1704 3 3 rawPart1704 rawPart1707))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
