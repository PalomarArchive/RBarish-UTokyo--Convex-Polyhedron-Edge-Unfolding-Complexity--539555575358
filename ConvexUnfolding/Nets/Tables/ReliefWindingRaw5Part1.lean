module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1170 through 1214
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1170 : (List.range' 1170 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1173 : (List.range' 1173 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1176 : (List.range' 1176 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1179 : (List.range' 1179 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1182 : (List.range' 1182 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1185 : (List.range' 1185 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1188 : (List.range' 1188 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1191 : (List.range' 1191 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1194 : (List.range' 1194 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1197 : (List.range' 1197 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1200 : (List.range' 1200 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1203 : (List.range' 1203 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1206 : (List.range' 1206 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1209 : (List.range' 1209 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1212 : (List.range' 1212 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup5_1 : (List.range' 1170 45).all rawCheck=true :=
  (checked_append 1170 21 24
    (checked_append 1170 9 12
      (checked_append 1170 3 6
        rawPart1170
        (checked_append 1173 3 3 rawPart1173 rawPart1176))
      (checked_append 1179 6 6
        (checked_append 1179 3 3 rawPart1179 rawPart1182)
        (checked_append 1185 3 3 rawPart1185 rawPart1188)))
    (checked_append 1191 12 12
      (checked_append 1191 6 6
        (checked_append 1191 3 3 rawPart1191 rawPart1194)
        (checked_append 1197 3 3 rawPart1197 rawPart1200))
      (checked_append 1203 6 6
        (checked_append 1203 3 3 rawPart1203 rawPart1206)
        (checked_append 1209 3 3 rawPart1209 rawPart1212))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
