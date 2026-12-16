module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rotated raw gradient classes on sheet 4
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rotPart116 : (List.range' 116 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart120 : (List.range' 120 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart124 : (List.range' 124 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart128 : (List.range' 128 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart132 : (List.range' 132 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart136 : (List.range' 136 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart140 : (List.range' 140 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart144 : (List.range' 144 1).all rotatedCheck=true := by decide +kernel

theorem rotationSheet4 : (List.range' 116 29).all rotatedCheck=true :=
  (checked_append 116 16 13
    (checked_append 116 8 8
      (checked_append 116 4 4 rotPart116 rotPart120)
      (checked_append 124 4 4 rotPart124 rotPart128))
    (checked_append 132 8 5
      (checked_append 132 4 4 rotPart132 rotPart136)
      (checked_append 140 4 1 rotPart140 rotPart144)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
