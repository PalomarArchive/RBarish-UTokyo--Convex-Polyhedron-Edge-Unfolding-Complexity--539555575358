module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1755 through 1796
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1755 : (List.range' 1755 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1758 : (List.range' 1758 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1761 : (List.range' 1761 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1764 : (List.range' 1764 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1767 : (List.range' 1767 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1770 : (List.range' 1770 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1773 : (List.range' 1773 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1776 : (List.range' 1776 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1779 : (List.range' 1779 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1782 : (List.range' 1782 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1785 : (List.range' 1785 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1788 : (List.range' 1788 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1791 : (List.range' 1791 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1794 : (List.range' 1794 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup7_4 : (List.range' 1755 42).all rawCheck=true :=
  (checked_append 1755 21 21
    (checked_append 1755 9 12
      (checked_append 1755 3 6
        rawPart1755
        (checked_append 1758 3 3 rawPart1758 rawPart1761))
      (checked_append 1764 6 6
        (checked_append 1764 3 3 rawPart1764 rawPart1767)
        (checked_append 1770 3 3 rawPart1770 rawPart1773)))
    (checked_append 1776 9 12
      (checked_append 1776 3 6
        rawPart1776
        (checked_append 1779 3 3 rawPart1779 rawPart1782))
      (checked_append 1785 6 6
        (checked_append 1785 3 3 rawPart1785 rawPart1788)
        (checked_append 1791 3 3 rawPart1791 rawPart1794))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
