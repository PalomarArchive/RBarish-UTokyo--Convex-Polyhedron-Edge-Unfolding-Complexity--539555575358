module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1305 through 1349
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1305 : (List.range' 1305 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1308 : (List.range' 1308 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1311 : (List.range' 1311 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1314 : (List.range' 1314 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1317 : (List.range' 1317 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1320 : (List.range' 1320 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1323 : (List.range' 1323 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1326 : (List.range' 1326 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1329 : (List.range' 1329 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1332 : (List.range' 1332 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1335 : (List.range' 1335 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1338 : (List.range' 1338 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1341 : (List.range' 1341 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1344 : (List.range' 1344 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1347 : (List.range' 1347 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup5_4 : (List.range' 1305 45).all rawCheck=true :=
  (checked_append 1305 21 24
    (checked_append 1305 9 12
      (checked_append 1305 3 6
        rawPart1305
        (checked_append 1308 3 3 rawPart1308 rawPart1311))
      (checked_append 1314 6 6
        (checked_append 1314 3 3 rawPart1314 rawPart1317)
        (checked_append 1320 3 3 rawPart1320 rawPart1323)))
    (checked_append 1326 12 12
      (checked_append 1326 6 6
        (checked_append 1326 3 3 rawPart1326 rawPart1329)
        (checked_append 1332 3 3 rawPart1332 rawPart1335))
      (checked_append 1338 6 6
        (checked_append 1338 3 3 rawPart1338 rawPart1341)
        (checked_append 1344 3 3 rawPart1344 rawPart1347))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
