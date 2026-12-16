module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1440 through 1484
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1440 : (List.range' 1440 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1443 : (List.range' 1443 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1446 : (List.range' 1446 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1449 : (List.range' 1449 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1452 : (List.range' 1452 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1455 : (List.range' 1455 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1458 : (List.range' 1458 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1461 : (List.range' 1461 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1464 : (List.range' 1464 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1467 : (List.range' 1467 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1470 : (List.range' 1470 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1473 : (List.range' 1473 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1476 : (List.range' 1476 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1479 : (List.range' 1479 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1482 : (List.range' 1482 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup6_2 : (List.range' 1440 45).all rawCheck=true :=
  (checked_append 1440 21 24
    (checked_append 1440 9 12
      (checked_append 1440 3 6
        rawPart1440
        (checked_append 1443 3 3 rawPart1443 rawPart1446))
      (checked_append 1449 6 6
        (checked_append 1449 3 3 rawPart1449 rawPart1452)
        (checked_append 1455 3 3 rawPart1455 rawPart1458)))
    (checked_append 1461 12 12
      (checked_append 1461 6 6
        (checked_append 1461 3 3 rawPart1461 rawPart1464)
        (checked_append 1467 3 3 rawPart1467 rawPart1470))
      (checked_append 1473 6 6
        (checked_append 1473 3 3 rawPart1473 rawPart1476)
        (checked_append 1479 3 3 rawPart1479 rawPart1482))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
