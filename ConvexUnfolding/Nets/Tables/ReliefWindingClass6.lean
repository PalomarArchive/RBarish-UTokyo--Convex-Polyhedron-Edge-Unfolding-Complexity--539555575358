module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exterior slope-class codes on sheet 6
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem classPart10782 : (List.range' 10782 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart10872 : (List.range' 10872 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart10962 : (List.range' 10962 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart11052 : (List.range' 11052 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart11142 : (List.range' 11142 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart11232 : (List.range' 11232 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart11322 : (List.range' 11322 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart11412 : (List.range' 11412 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart11502 : (List.range' 11502 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart11592 : (List.range' 11592 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart11682 : (List.range' 11682 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart11772 : (List.range' 11772 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart11862 : (List.range' 11862 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart11952 : (List.range' 11952 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart12042 : (List.range' 12042 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart12132 : (List.range' 12132 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart12222 : (List.range' 12222 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart12312 : (List.range' 12312 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart12402 : (List.range' 12402 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart12492 : (List.range' 12492 87).all classCheck=true := by decide +kernel

theorem classes6 : (List.range' 10782 1797).all classCheck=true :=
  (checked_append 10782 900 897
    (checked_append 10782 450 450
      (checked_append 10782 180 270
        (checked_append 10782 90 90 classPart10782 classPart10872)
        (checked_append 10962 90 180
          classPart10962
          (checked_append 11052 90 90 classPart11052 classPart11142)))
      (checked_append 11232 180 270
        (checked_append 11232 90 90 classPart11232 classPart11322)
        (checked_append 11412 90 180
          classPart11412
          (checked_append 11502 90 90 classPart11502 classPart11592))))
    (checked_append 11682 450 447
      (checked_append 11682 180 270
        (checked_append 11682 90 90 classPart11682 classPart11772)
        (checked_append 11862 90 180
          classPart11862
          (checked_append 11952 90 90 classPart11952 classPart12042)))
      (checked_append 12132 180 267
        (checked_append 12132 90 90 classPart12132 classPart12222)
        (checked_append 12312 90 177
          classPart12312
          (checked_append 12402 90 87 classPart12402 classPart12492)))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
