module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rotated raw gradient classes on sheet 3
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rotPart87 : (List.range' 87 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart91 : (List.range' 91 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart95 : (List.range' 95 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart99 : (List.range' 99 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart103 : (List.range' 103 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart107 : (List.range' 107 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart111 : (List.range' 111 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart115 : (List.range' 115 1).all rotatedCheck=true := by decide +kernel

theorem rotationSheet3 : (List.range' 87 29).all rotatedCheck=true :=
  (checked_append 87 16 13
    (checked_append 87 8 8
      (checked_append 87 4 4 rotPart87 rotPart91)
      (checked_append 95 4 4 rotPart95 rotPart99))
    (checked_append 103 8 5
      (checked_append 103 4 4 rotPart103 rotPart107)
      (checked_append 111 4 1 rotPart111 rotPart115)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
