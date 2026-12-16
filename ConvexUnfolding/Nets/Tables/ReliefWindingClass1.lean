module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exterior slope-class codes on sheet 1
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem classPart1797 : (List.range' 1797 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart1887 : (List.range' 1887 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart1977 : (List.range' 1977 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart2067 : (List.range' 2067 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart2157 : (List.range' 2157 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart2247 : (List.range' 2247 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart2337 : (List.range' 2337 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart2427 : (List.range' 2427 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart2517 : (List.range' 2517 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart2607 : (List.range' 2607 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart2697 : (List.range' 2697 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart2787 : (List.range' 2787 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart2877 : (List.range' 2877 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart2967 : (List.range' 2967 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart3057 : (List.range' 3057 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart3147 : (List.range' 3147 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart3237 : (List.range' 3237 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart3327 : (List.range' 3327 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart3417 : (List.range' 3417 90).all classCheck=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem classPart3507 : (List.range' 3507 87).all classCheck=true := by decide +kernel

theorem classes1 : (List.range' 1797 1797).all classCheck=true :=
  (checked_append 1797 900 897
    (checked_append 1797 450 450
      (checked_append 1797 180 270
        (checked_append 1797 90 90 classPart1797 classPart1887)
        (checked_append 1977 90 180
          classPart1977
          (checked_append 2067 90 90 classPart2067 classPart2157)))
      (checked_append 2247 180 270
        (checked_append 2247 90 90 classPart2247 classPart2337)
        (checked_append 2427 90 180
          classPart2427
          (checked_append 2517 90 90 classPart2517 classPart2607))))
    (checked_append 2697 450 447
      (checked_append 2697 180 270
        (checked_append 2697 90 90 classPart2697 classPart2787)
        (checked_append 2877 90 180
          classPart2877
          (checked_append 2967 90 90 classPart2967 classPart3057)))
      (checked_append 3147 180 267
        (checked_append 3147 90 90 classPart3147 classPart3237)
        (checked_append 3327 90 177
          classPart3327
          (checked_append 3417 90 87 classPart3417 classPart3507)))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
