module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exterior slope-class codes on sheet 3
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem classPart5391 : (List.range' 5391 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart5481 : (List.range' 5481 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart5571 : (List.range' 5571 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart5661 : (List.range' 5661 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart5751 : (List.range' 5751 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart5841 : (List.range' 5841 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart5931 : (List.range' 5931 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart6021 : (List.range' 6021 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart6111 : (List.range' 6111 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart6201 : (List.range' 6201 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart6291 : (List.range' 6291 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart6381 : (List.range' 6381 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart6471 : (List.range' 6471 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart6561 : (List.range' 6561 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart6651 : (List.range' 6651 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart6741 : (List.range' 6741 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart6831 : (List.range' 6831 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart6921 : (List.range' 6921 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart7011 : (List.range' 7011 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart7101 : (List.range' 7101 87).all classCheck=true := by decide +kernel

theorem classes3 : (List.range' 5391 1797).all classCheck=true :=
  (checked_append 5391 900 897
    (checked_append 5391 450 450
      (checked_append 5391 180 270
        (checked_append 5391 90 90 classPart5391 classPart5481)
        (checked_append 5571 90 180
          classPart5571
          (checked_append 5661 90 90 classPart5661 classPart5751)))
      (checked_append 5841 180 270
        (checked_append 5841 90 90 classPart5841 classPart5931)
        (checked_append 6021 90 180
          classPart6021
          (checked_append 6111 90 90 classPart6111 classPart6201))))
    (checked_append 6291 450 447
      (checked_append 6291 180 270
        (checked_append 6291 90 90 classPart6291 classPart6381)
        (checked_append 6471 90 180
          classPart6471
          (checked_append 6561 90 90 classPart6561 classPart6651)))
      (checked_append 6741 180 267
        (checked_append 6741 90 90 classPart6741 classPart6831)
        (checked_append 6921 90 177
          classPart6921
          (checked_append 7011 90 87 classPart7011 classPart7101)))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
