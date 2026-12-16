module
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityTable
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer velocities at the fixed contact faces and turns
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem vel320 : (List.range' 320 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel336 : (List.range' 336 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel352 : (List.range' 352 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel368 : (List.range' 368 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel384 : (List.range' 384 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel400 : (List.range' 400 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel416 : (List.range' 416 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel432 : (List.range' 432 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel448 : (List.range' 448 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel464 : (List.range' 464 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel480 : (List.range' 480 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel496 : (List.range' 496 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel512 : (List.range' 512 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel528 : (List.range' 528 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel544 : (List.range' 544 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel560 : (List.range' 560 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel576 : (List.range' 576 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel592 : (List.range' 592 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel608 : (List.range' 608 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel624 : (List.range' 624 16).all velocityMatches=true := by decide +kernel
theorem fast_velocity_320 (i : Nat) (lo : 320≤i) (hi : i<640) : fastVelocityZ i=velocityZ i := by
  have h : (List.range' 320 320).all velocityMatches=true :=
    (checked_append 320 160 160 (checked_append 320 80 80 (checked_append 320 32 48 (checked_append 320 16 16 vel320 vel336) (checked_append 352 16 32 vel352 (checked_append 368 16 16 vel368 vel384))) (checked_append 400 32 48 (checked_append 400 16 16 vel400 vel416) (checked_append 432 16 32 vel432 (checked_append 448 16 16 vel448 vel464)))) (checked_append 480 80 80 (checked_append 480 32 48 (checked_append 480 16 16 vel480 vel496) (checked_append 512 16 32 vel512 (checked_append 528 16 16 vel528 vel544))) (checked_append 560 32 48 (checked_append 560 16 16 vel560 vel576) (checked_append 592 16 32 vel592 (checked_append 608 16 16 vel608 vel624)))))
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩))
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
