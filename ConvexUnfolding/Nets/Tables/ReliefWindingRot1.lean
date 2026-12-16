module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rotated raw gradient classes on sheet 1
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rotPart29 : (List.range' 29 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart33 : (List.range' 33 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart37 : (List.range' 37 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart41 : (List.range' 41 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart45 : (List.range' 45 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart49 : (List.range' 49 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart53 : (List.range' 53 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart57 : (List.range' 57 1).all rotatedCheck=true := by decide +kernel

theorem rotationSheet1 : (List.range' 29 29).all rotatedCheck=true :=
  (checked_append 29 16 13
    (checked_append 29 8 8
      (checked_append 29 4 4 rotPart29 rotPart33)
      (checked_append 37 4 4 rotPart37 rotPart41))
    (checked_append 45 8 5
      (checked_append 45 4 4 rotPart45 rotPart49)
      (checked_append 53 4 1 rotPart53 rotPart57)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
