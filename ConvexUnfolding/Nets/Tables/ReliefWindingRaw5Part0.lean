module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1125 through 1169
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1125 : (List.range' 1125 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1128 : (List.range' 1128 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1131 : (List.range' 1131 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1134 : (List.range' 1134 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1137 : (List.range' 1137 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1140 : (List.range' 1140 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1143 : (List.range' 1143 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1146 : (List.range' 1146 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1149 : (List.range' 1149 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1152 : (List.range' 1152 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1155 : (List.range' 1155 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1158 : (List.range' 1158 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1161 : (List.range' 1161 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1164 : (List.range' 1164 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1167 : (List.range' 1167 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup5_0 : (List.range' 1125 45).all rawCheck=true :=
  (checked_append 1125 21 24
    (checked_append 1125 9 12
      (checked_append 1125 3 6
        rawPart1125
        (checked_append 1128 3 3 rawPart1128 rawPart1131))
      (checked_append 1134 6 6
        (checked_append 1134 3 3 rawPart1134 rawPart1137)
        (checked_append 1140 3 3 rawPart1140 rawPart1143)))
    (checked_append 1146 12 12
      (checked_append 1146 6 6
        (checked_append 1146 3 3 rawPart1146 rawPart1149)
        (checked_append 1152 3 3 rawPart1152 rawPart1155))
      (checked_append 1158 6 6
        (checked_append 1158 3 3 rawPart1158 rawPart1161)
        (checked_append 1164 3 3 rawPart1164 rawPart1167))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
