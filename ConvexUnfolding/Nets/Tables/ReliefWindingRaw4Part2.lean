module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 990 through 1034
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart990 : (List.range' 990 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart993 : (List.range' 993 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart996 : (List.range' 996 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart999 : (List.range' 999 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1002 : (List.range' 1002 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1005 : (List.range' 1005 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1008 : (List.range' 1008 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1011 : (List.range' 1011 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1014 : (List.range' 1014 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1017 : (List.range' 1017 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1020 : (List.range' 1020 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1023 : (List.range' 1023 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1026 : (List.range' 1026 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1029 : (List.range' 1029 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1032 : (List.range' 1032 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup4_2 : (List.range' 990 45).all rawCheck=true :=
  (checked_append 990 21 24
    (checked_append 990 9 12
      (checked_append 990 3 6
        rawPart990
        (checked_append 993 3 3 rawPart993 rawPart996))
      (checked_append 999 6 6
        (checked_append 999 3 3 rawPart999 rawPart1002)
        (checked_append 1005 3 3 rawPart1005 rawPart1008)))
    (checked_append 1011 12 12
      (checked_append 1011 6 6
        (checked_append 1011 3 3 rawPart1011 rawPart1014)
        (checked_append 1017 3 3 rawPart1017 rawPart1020))
      (checked_append 1023 6 6
        (checked_append 1023 3 3 rawPart1023 rawPart1026)
        (checked_append 1029 3 3 rawPart1029 rawPart1032))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
