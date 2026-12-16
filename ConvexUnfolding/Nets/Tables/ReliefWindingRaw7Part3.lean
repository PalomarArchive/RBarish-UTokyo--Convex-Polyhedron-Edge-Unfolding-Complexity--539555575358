module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1710 through 1754
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1710 : (List.range' 1710 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1713 : (List.range' 1713 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1716 : (List.range' 1716 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1719 : (List.range' 1719 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1722 : (List.range' 1722 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1725 : (List.range' 1725 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1728 : (List.range' 1728 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1731 : (List.range' 1731 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1734 : (List.range' 1734 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1737 : (List.range' 1737 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1740 : (List.range' 1740 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1743 : (List.range' 1743 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1746 : (List.range' 1746 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1749 : (List.range' 1749 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1752 : (List.range' 1752 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup7_3 : (List.range' 1710 45).all rawCheck=true :=
  (checked_append 1710 21 24
    (checked_append 1710 9 12
      (checked_append 1710 3 6
        rawPart1710
        (checked_append 1713 3 3 rawPart1713 rawPart1716))
      (checked_append 1719 6 6
        (checked_append 1719 3 3 rawPart1719 rawPart1722)
        (checked_append 1725 3 3 rawPart1725 rawPart1728)))
    (checked_append 1731 12 12
      (checked_append 1731 6 6
        (checked_append 1731 3 3 rawPart1731 rawPart1734)
        (checked_append 1737 3 3 rawPart1737 rawPart1740))
      (checked_append 1743 6 6
        (checked_append 1743 3 3 rawPart1743 rawPart1746)
        (checked_append 1749 3 3 rawPart1749 rawPart1752))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
