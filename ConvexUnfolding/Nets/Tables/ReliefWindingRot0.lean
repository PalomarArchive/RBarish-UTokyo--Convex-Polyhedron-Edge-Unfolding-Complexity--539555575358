module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rotated raw gradient classes on sheet 0
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rotPart0 : (List.range' 0 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart4 : (List.range' 4 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart8 : (List.range' 8 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart12 : (List.range' 12 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart16 : (List.range' 16 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart20 : (List.range' 20 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart24 : (List.range' 24 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart28 : (List.range' 28 1).all rotatedCheck=true := by decide +kernel

theorem rotationSheet0 : (List.range' 0 29).all rotatedCheck=true :=
  (checked_append 0 16 13
    (checked_append 0 8 8
      (checked_append 0 4 4 rotPart0 rotPart4)
      (checked_append 8 4 4 rotPart8 rotPart12))
    (checked_append 16 8 5
      (checked_append 16 4 4 rotPart16 rotPart20)
      (checked_append 24 4 1 rotPart24 rotPart28)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
