module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1395 through 1439
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1395 : (List.range' 1395 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1398 : (List.range' 1398 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1401 : (List.range' 1401 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1404 : (List.range' 1404 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1407 : (List.range' 1407 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1410 : (List.range' 1410 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1413 : (List.range' 1413 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1416 : (List.range' 1416 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1419 : (List.range' 1419 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1422 : (List.range' 1422 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1425 : (List.range' 1425 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1428 : (List.range' 1428 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1431 : (List.range' 1431 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1434 : (List.range' 1434 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1437 : (List.range' 1437 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup6_1 : (List.range' 1395 45).all rawCheck=true :=
  (checked_append 1395 21 24
    (checked_append 1395 9 12
      (checked_append 1395 3 6
        rawPart1395
        (checked_append 1398 3 3 rawPart1398 rawPart1401))
      (checked_append 1404 6 6
        (checked_append 1404 3 3 rawPart1404 rawPart1407)
        (checked_append 1410 3 3 rawPart1410 rawPart1413)))
    (checked_append 1416 12 12
      (checked_append 1416 6 6
        (checked_append 1416 3 3 rawPart1416 rawPart1419)
        (checked_append 1422 3 3 rawPart1422 rawPart1425))
      (checked_append 1428 6 6
        (checked_append 1428 3 3 rawPart1428 rawPart1431)
        (checked_append 1434 3 3 rawPart1434 rawPart1437))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
