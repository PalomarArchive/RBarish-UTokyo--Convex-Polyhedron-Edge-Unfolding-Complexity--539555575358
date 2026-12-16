module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1260 through 1304
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1260 : (List.range' 1260 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1263 : (List.range' 1263 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1266 : (List.range' 1266 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1269 : (List.range' 1269 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1272 : (List.range' 1272 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1275 : (List.range' 1275 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1278 : (List.range' 1278 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1281 : (List.range' 1281 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1284 : (List.range' 1284 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1287 : (List.range' 1287 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1290 : (List.range' 1290 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1293 : (List.range' 1293 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1296 : (List.range' 1296 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1299 : (List.range' 1299 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1302 : (List.range' 1302 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup5_3 : (List.range' 1260 45).all rawCheck=true :=
  (checked_append 1260 21 24
    (checked_append 1260 9 12
      (checked_append 1260 3 6
        rawPart1260
        (checked_append 1263 3 3 rawPart1263 rawPart1266))
      (checked_append 1269 6 6
        (checked_append 1269 3 3 rawPart1269 rawPart1272)
        (checked_append 1275 3 3 rawPart1275 rawPart1278)))
    (checked_append 1281 12 12
      (checked_append 1281 6 6
        (checked_append 1281 3 3 rawPart1281 rawPart1284)
        (checked_append 1287 3 3 rawPart1287 rawPart1290))
      (checked_append 1293 6 6
        (checked_append 1293 3 3 rawPart1293 rawPart1296)
        (checked_append 1299 3 3 rawPart1299 rawPart1302))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
