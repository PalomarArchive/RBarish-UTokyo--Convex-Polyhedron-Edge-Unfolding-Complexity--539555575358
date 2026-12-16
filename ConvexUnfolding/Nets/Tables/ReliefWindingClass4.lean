module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exterior slope-class codes on sheet 4
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem classPart7188 : (List.range' 7188 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart7278 : (List.range' 7278 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart7368 : (List.range' 7368 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart7458 : (List.range' 7458 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart7548 : (List.range' 7548 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart7638 : (List.range' 7638 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart7728 : (List.range' 7728 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart7818 : (List.range' 7818 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart7908 : (List.range' 7908 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart7998 : (List.range' 7998 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart8088 : (List.range' 8088 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart8178 : (List.range' 8178 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart8268 : (List.range' 8268 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart8358 : (List.range' 8358 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart8448 : (List.range' 8448 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart8538 : (List.range' 8538 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart8628 : (List.range' 8628 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart8718 : (List.range' 8718 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart8808 : (List.range' 8808 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart8898 : (List.range' 8898 87).all classCheck=true := by decide +kernel

theorem classes4 : (List.range' 7188 1797).all classCheck=true :=
  (checked_append 7188 900 897
    (checked_append 7188 450 450
      (checked_append 7188 180 270
        (checked_append 7188 90 90 classPart7188 classPart7278)
        (checked_append 7368 90 180
          classPart7368
          (checked_append 7458 90 90 classPart7458 classPart7548)))
      (checked_append 7638 180 270
        (checked_append 7638 90 90 classPart7638 classPart7728)
        (checked_append 7818 90 180
          classPart7818
          (checked_append 7908 90 90 classPart7908 classPart7998))))
    (checked_append 8088 450 447
      (checked_append 8088 180 270
        (checked_append 8088 90 90 classPart8088 classPart8178)
        (checked_append 8268 90 180
          classPart8268
          (checked_append 8358 90 90 classPart8358 classPart8448)))
      (checked_append 8538 180 267
        (checked_append 8538 90 90 classPart8538 classPart8628)
        (checked_append 8718 90 177
          classPart8718
          (checked_append 8808 90 87 classPart8808 classPart8898)))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
