module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rotated raw gradient classes on sheet 5
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rotPart145 : (List.range' 145 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart149 : (List.range' 149 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart153 : (List.range' 153 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart157 : (List.range' 157 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart161 : (List.range' 161 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart165 : (List.range' 165 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart169 : (List.range' 169 4).all rotatedCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem rotPart173 : (List.range' 173 1).all rotatedCheck=true := by decide +kernel

theorem rotationSheet5 : (List.range' 145 29).all rotatedCheck=true :=
  (checked_append 145 16 13
    (checked_append 145 8 8
      (checked_append 145 4 4 rotPart145 rotPart149)
      (checked_append 153 4 4 rotPart153 rotPart157))
    (checked_append 161 8 5
      (checked_append 161 4 4 rotPart161 rotPart165)
      (checked_append 169 4 1 rotPart169 rotPart173)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
