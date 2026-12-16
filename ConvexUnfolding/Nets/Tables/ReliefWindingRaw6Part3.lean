module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1485 through 1529
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1485 : (List.range' 1485 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1488 : (List.range' 1488 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1491 : (List.range' 1491 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1494 : (List.range' 1494 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1497 : (List.range' 1497 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1500 : (List.range' 1500 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1503 : (List.range' 1503 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1506 : (List.range' 1506 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1509 : (List.range' 1509 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1512 : (List.range' 1512 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1515 : (List.range' 1515 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1518 : (List.range' 1518 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1521 : (List.range' 1521 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1524 : (List.range' 1524 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1527 : (List.range' 1527 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup6_3 : (List.range' 1485 45).all rawCheck=true :=
  (checked_append 1485 21 24
    (checked_append 1485 9 12
      (checked_append 1485 3 6
        rawPart1485
        (checked_append 1488 3 3 rawPart1488 rawPart1491))
      (checked_append 1494 6 6
        (checked_append 1494 3 3 rawPart1494 rawPart1497)
        (checked_append 1500 3 3 rawPart1500 rawPart1503)))
    (checked_append 1506 12 12
      (checked_append 1506 6 6
        (checked_append 1506 3 3 rawPart1506 rawPart1509)
        (checked_append 1512 3 3 rawPart1512 rawPart1515))
      (checked_append 1518 6 6
        (checked_append 1518 3 3 rawPart1518 rawPart1521)
        (checked_append 1524 3 3 rawPart1524 rawPart1527))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
