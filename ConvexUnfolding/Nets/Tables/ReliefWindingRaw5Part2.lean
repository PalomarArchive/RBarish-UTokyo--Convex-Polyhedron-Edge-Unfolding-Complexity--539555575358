module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1215 through 1259
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1215 : (List.range' 1215 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1218 : (List.range' 1218 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1221 : (List.range' 1221 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1224 : (List.range' 1224 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1227 : (List.range' 1227 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1230 : (List.range' 1230 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1233 : (List.range' 1233 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1236 : (List.range' 1236 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1239 : (List.range' 1239 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1242 : (List.range' 1242 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1245 : (List.range' 1245 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1248 : (List.range' 1248 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1251 : (List.range' 1251 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1254 : (List.range' 1254 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1257 : (List.range' 1257 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup5_2 : (List.range' 1215 45).all rawCheck=true :=
  (checked_append 1215 21 24
    (checked_append 1215 9 12
      (checked_append 1215 3 6
        rawPart1215
        (checked_append 1218 3 3 rawPart1218 rawPart1221))
      (checked_append 1224 6 6
        (checked_append 1224 3 3 rawPart1224 rawPart1227)
        (checked_append 1230 3 3 rawPart1230 rawPart1233)))
    (checked_append 1236 12 12
      (checked_append 1236 6 6
        (checked_append 1236 3 3 rawPart1236 rawPart1239)
        (checked_append 1242 3 3 rawPart1242 rawPart1245))
      (checked_append 1248 6 6
        (checked_append 1248 3 3 rawPart1248 rawPart1251)
        (checked_append 1254 3 3 rawPart1254 rawPart1257))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
