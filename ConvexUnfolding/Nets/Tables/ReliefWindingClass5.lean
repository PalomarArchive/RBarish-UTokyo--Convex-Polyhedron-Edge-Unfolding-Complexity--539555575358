module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exterior slope-class codes on sheet 5
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem classPart8985 : (List.range' 8985 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart9075 : (List.range' 9075 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart9165 : (List.range' 9165 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart9255 : (List.range' 9255 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart9345 : (List.range' 9345 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart9435 : (List.range' 9435 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart9525 : (List.range' 9525 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart9615 : (List.range' 9615 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart9705 : (List.range' 9705 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart9795 : (List.range' 9795 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart9885 : (List.range' 9885 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart9975 : (List.range' 9975 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart10065 : (List.range' 10065 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart10155 : (List.range' 10155 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart10245 : (List.range' 10245 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart10335 : (List.range' 10335 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart10425 : (List.range' 10425 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart10515 : (List.range' 10515 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart10605 : (List.range' 10605 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart10695 : (List.range' 10695 87).all classCheck=true := by decide +kernel

theorem classes5 : (List.range' 8985 1797).all classCheck=true :=
  (checked_append 8985 900 897
    (checked_append 8985 450 450
      (checked_append 8985 180 270
        (checked_append 8985 90 90 classPart8985 classPart9075)
        (checked_append 9165 90 180
          classPart9165
          (checked_append 9255 90 90 classPart9255 classPart9345)))
      (checked_append 9435 180 270
        (checked_append 9435 90 90 classPart9435 classPart9525)
        (checked_append 9615 90 180
          classPart9615
          (checked_append 9705 90 90 classPart9705 classPart9795))))
    (checked_append 9885 450 447
      (checked_append 9885 180 270
        (checked_append 9885 90 90 classPart9885 classPart9975)
        (checked_append 10065 90 180
          classPart10065
          (checked_append 10155 90 90 classPart10155 classPart10245)))
      (checked_append 10335 180 267
        (checked_append 10335 90 90 classPart10335 classPart10425)
        (checked_append 10515 90 177
          classPart10515
          (checked_append 10605 90 87 classPart10605 classPart10695)))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
