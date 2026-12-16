module
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityTable
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer velocities at the fixed contact faces and turns
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem vel1280 : (List.range' 1280 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1296 : (List.range' 1296 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1312 : (List.range' 1312 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1328 : (List.range' 1328 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1344 : (List.range' 1344 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1360 : (List.range' 1360 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1376 : (List.range' 1376 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1392 : (List.range' 1392 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1408 : (List.range' 1408 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1424 : (List.range' 1424 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1440 : (List.range' 1440 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1456 : (List.range' 1456 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1472 : (List.range' 1472 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1488 : (List.range' 1488 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1504 : (List.range' 1504 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1520 : (List.range' 1520 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1536 : (List.range' 1536 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1552 : (List.range' 1552 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1568 : (List.range' 1568 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1584 : (List.range' 1584 16).all velocityMatches=true := by decide +kernel
theorem fast_velocity_1280 (i : Nat) (lo : 1280≤i) (hi : i<1600) : fastVelocityZ i=velocityZ i := by
  have h : (List.range' 1280 320).all velocityMatches=true :=
    (checked_append 1280 160 160 (checked_append 1280 80 80 (checked_append 1280 32 48 (checked_append 1280 16 16 vel1280 vel1296) (checked_append 1312 16 32 vel1312 (checked_append 1328 16 16 vel1328 vel1344))) (checked_append 1360 32 48 (checked_append 1360 16 16 vel1360 vel1376) (checked_append 1392 16 32 vel1392 (checked_append 1408 16 16 vel1408 vel1424)))) (checked_append 1440 80 80 (checked_append 1440 32 48 (checked_append 1440 16 16 vel1440 vel1456) (checked_append 1472 16 32 vel1472 (checked_append 1488 16 16 vel1488 vel1504))) (checked_append 1520 32 48 (checked_append 1520 16 16 vel1520 vel1536) (checked_append 1552 16 32 vel1552 (checked_append 1568 16 16 vel1568 vel1584)))))
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩))
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
