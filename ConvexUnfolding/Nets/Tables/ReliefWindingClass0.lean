module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exterior slope-class codes on sheet 0
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem classPart0 : (List.range' 0 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart90 : (List.range' 90 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart180 : (List.range' 180 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart270 : (List.range' 270 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart360 : (List.range' 360 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart450 : (List.range' 450 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart540 : (List.range' 540 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart630 : (List.range' 630 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart720 : (List.range' 720 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart810 : (List.range' 810 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart900 : (List.range' 900 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart990 : (List.range' 990 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart1080 : (List.range' 1080 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart1170 : (List.range' 1170 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart1260 : (List.range' 1260 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart1350 : (List.range' 1350 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart1440 : (List.range' 1440 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart1530 : (List.range' 1530 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart1620 : (List.range' 1620 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart1710 : (List.range' 1710 87).all classCheck=true := by decide +kernel

theorem classes0 : (List.range' 0 1797).all classCheck=true :=
  (checked_append 0 900 897
    (checked_append 0 450 450
      (checked_append 0 180 270
        (checked_append 0 90 90 classPart0 classPart90)
        (checked_append 180 90 180
          classPart180
          (checked_append 270 90 90 classPart270 classPart360)))
      (checked_append 450 180 270
        (checked_append 450 90 90 classPart450 classPart540)
        (checked_append 630 90 180
          classPart630
          (checked_append 720 90 90 classPart720 classPart810))))
    (checked_append 900 450 447
      (checked_append 900 180 270
        (checked_append 900 90 90 classPart900 classPart990)
        (checked_append 1080 90 180
          classPart1080
          (checked_append 1170 90 90 classPart1170 classPart1260)))
      (checked_append 1350 180 267
        (checked_append 1350 90 90 classPart1350 classPart1440)
        (checked_append 1530 90 177
          classPart1530
          (checked_append 1620 90 87 classPart1620 classPart1710)))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
