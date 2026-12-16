module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rotated raw gradient classes on sheet 2
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rotPart58 : (List.range' 58 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart62 : (List.range' 62 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart66 : (List.range' 66 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart70 : (List.range' 70 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart74 : (List.range' 74 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart78 : (List.range' 78 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart82 : (List.range' 82 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart86 : (List.range' 86 1).all rotatedCheck=true := by decide +kernel

theorem rotationSheet2 : (List.range' 58 29).all rotatedCheck=true :=
  (checked_append 58 16 13
    (checked_append 58 8 8
      (checked_append 58 4 4 rotPart58 rotPart62)
      (checked_append 66 4 4 rotPart66 rotPart70))
    (checked_append 74 8 5
      (checked_append 74 4 4 rotPart74 rotPart78)
      (checked_append 82 4 1 rotPart82 rotPart86)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
