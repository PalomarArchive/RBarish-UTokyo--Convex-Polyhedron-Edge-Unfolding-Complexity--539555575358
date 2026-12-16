module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1350 through 1394
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1350 : (List.range' 1350 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1353 : (List.range' 1353 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1356 : (List.range' 1356 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1359 : (List.range' 1359 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1362 : (List.range' 1362 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1365 : (List.range' 1365 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1368 : (List.range' 1368 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1371 : (List.range' 1371 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1374 : (List.range' 1374 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1377 : (List.range' 1377 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1380 : (List.range' 1380 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1383 : (List.range' 1383 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1386 : (List.range' 1386 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1389 : (List.range' 1389 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1392 : (List.range' 1392 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup6_0 : (List.range' 1350 45).all rawCheck=true :=
  (checked_append 1350 21 24
    (checked_append 1350 9 12
      (checked_append 1350 3 6
        rawPart1350
        (checked_append 1353 3 3 rawPart1353 rawPart1356))
      (checked_append 1359 6 6
        (checked_append 1359 3 3 rawPart1359 rawPart1362)
        (checked_append 1365 3 3 rawPart1365 rawPart1368)))
    (checked_append 1371 12 12
      (checked_append 1371 6 6
        (checked_append 1371 3 3 rawPart1371 rawPart1374)
        (checked_append 1377 3 3 rawPart1377 rawPart1380))
      (checked_append 1383 6 6
        (checked_append 1383 3 3 rawPart1383 rawPart1386)
        (checked_append 1389 3 3 rawPart1389 rawPart1392))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
