module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rotated raw gradient classes on sheet 6
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rotPart174 : (List.range' 174 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart178 : (List.range' 178 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart182 : (List.range' 182 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart186 : (List.range' 186 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart190 : (List.range' 190 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart194 : (List.range' 194 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart198 : (List.range' 198 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart202 : (List.range' 202 1).all rotatedCheck=true := by decide +kernel

theorem rotationSheet6 : (List.range' 174 29).all rotatedCheck=true :=
  (checked_append 174 16 13
    (checked_append 174 8 8
      (checked_append 174 4 4 rotPart174 rotPart178)
      (checked_append 182 4 4 rotPart182 rotPart186))
    (checked_append 190 8 5
      (checked_append 190 4 4 rotPart190 rotPart194)
      (checked_append 198 4 1 rotPart198 rotPart202)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
