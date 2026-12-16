module
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityTable
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer velocities at the fixed contact faces and turns
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem vel960 : (List.range' 960 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel976 : (List.range' 976 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel992 : (List.range' 992 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1008 : (List.range' 1008 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1024 : (List.range' 1024 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1040 : (List.range' 1040 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1056 : (List.range' 1056 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1072 : (List.range' 1072 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1088 : (List.range' 1088 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1104 : (List.range' 1104 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1120 : (List.range' 1120 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1136 : (List.range' 1136 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1152 : (List.range' 1152 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1168 : (List.range' 1168 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1184 : (List.range' 1184 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1200 : (List.range' 1200 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1216 : (List.range' 1216 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1232 : (List.range' 1232 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1248 : (List.range' 1248 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1264 : (List.range' 1264 16).all velocityMatches=true := by decide +kernel
theorem fast_velocity_960 (i : Nat) (lo : 960≤i) (hi : i<1280) : fastVelocityZ i=velocityZ i := by
  have h : (List.range' 960 320).all velocityMatches=true :=
    (checked_append 960 160 160 (checked_append 960 80 80 (checked_append 960 32 48 (checked_append 960 16 16 vel960 vel976) (checked_append 992 16 32 vel992 (checked_append 1008 16 16 vel1008 vel1024))) (checked_append 1040 32 48 (checked_append 1040 16 16 vel1040 vel1056) (checked_append 1072 16 32 vel1072 (checked_append 1088 16 16 vel1088 vel1104)))) (checked_append 1120 80 80 (checked_append 1120 32 48 (checked_append 1120 16 16 vel1120 vel1136) (checked_append 1152 16 32 vel1152 (checked_append 1168 16 16 vel1168 vel1184))) (checked_append 1200 32 48 (checked_append 1200 16 16 vel1200 vel1216) (checked_append 1232 16 32 vel1232 (checked_append 1248 16 16 vel1248 vel1264)))))
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩))
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
