module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1080 through 1124
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1080 : (List.range' 1080 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1083 : (List.range' 1083 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1086 : (List.range' 1086 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1089 : (List.range' 1089 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1092 : (List.range' 1092 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1095 : (List.range' 1095 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1098 : (List.range' 1098 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1101 : (List.range' 1101 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1104 : (List.range' 1104 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1107 : (List.range' 1107 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1110 : (List.range' 1110 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1113 : (List.range' 1113 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1116 : (List.range' 1116 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1119 : (List.range' 1119 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1122 : (List.range' 1122 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup4_4 : (List.range' 1080 45).all rawCheck=true :=
  (checked_append 1080 21 24
    (checked_append 1080 9 12
      (checked_append 1080 3 6
        rawPart1080
        (checked_append 1083 3 3 rawPart1083 rawPart1086))
      (checked_append 1089 6 6
        (checked_append 1089 3 3 rawPart1089 rawPart1092)
        (checked_append 1095 3 3 rawPart1095 rawPart1098)))
    (checked_append 1101 12 12
      (checked_append 1101 6 6
        (checked_append 1101 3 3 rawPart1101 rawPart1104)
        (checked_append 1107 3 3 rawPart1107 rawPart1110))
      (checked_append 1113 6 6
        (checked_append 1113 3 3 rawPart1113 rawPart1116)
        (checked_append 1119 3 3 rawPart1119 rawPart1122))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
