module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exterior slope-class codes on sheet 2
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem classPart3594 : (List.range' 3594 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart3684 : (List.range' 3684 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart3774 : (List.range' 3774 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart3864 : (List.range' 3864 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart3954 : (List.range' 3954 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart4044 : (List.range' 4044 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart4134 : (List.range' 4134 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart4224 : (List.range' 4224 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart4314 : (List.range' 4314 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart4404 : (List.range' 4404 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart4494 : (List.range' 4494 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart4584 : (List.range' 4584 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart4674 : (List.range' 4674 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart4764 : (List.range' 4764 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart4854 : (List.range' 4854 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart4944 : (List.range' 4944 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart5034 : (List.range' 5034 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart5124 : (List.range' 5124 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart5214 : (List.range' 5214 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart5304 : (List.range' 5304 87).all classCheck=true := by decide +kernel

theorem classes2 : (List.range' 3594 1797).all classCheck=true :=
  (checked_append 3594 900 897
    (checked_append 3594 450 450
      (checked_append 3594 180 270
        (checked_append 3594 90 90 classPart3594 classPart3684)
        (checked_append 3774 90 180
          classPart3774
          (checked_append 3864 90 90 classPart3864 classPart3954)))
      (checked_append 4044 180 270
        (checked_append 4044 90 90 classPart4044 classPart4134)
        (checked_append 4224 90 180
          classPart4224
          (checked_append 4314 90 90 classPart4314 classPart4404))))
    (checked_append 4494 450 447
      (checked_append 4494 180 270
        (checked_append 4494 90 90 classPart4494 classPart4584)
        (checked_append 4674 90 180
          classPart4674
          (checked_append 4764 90 90 classPart4764 classPart4854)))
      (checked_append 4944 180 267
        (checked_append 4944 90 90 classPart4944 classPart5034)
        (checked_append 5124 90 177
          classPart5124
          (checked_append 5214 90 87 classPart5214 classPart5304)))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
