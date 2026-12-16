module
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityTable
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer velocities at the fixed contact faces and turns
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem vel2240 : (List.range' 2240 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2256 : (List.range' 2256 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2272 : (List.range' 2272 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2288 : (List.range' 2288 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2304 : (List.range' 2304 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2320 : (List.range' 2320 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2336 : (List.range' 2336 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2352 : (List.range' 2352 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2368 : (List.range' 2368 13).all velocityMatches=true := by decide +kernel
theorem fast_velocity_2240 (i : Nat) (lo : 2240≤i) (hi : i<2381) : fastVelocityZ i=velocityZ i := by
  have h : (List.range' 2240 141).all velocityMatches=true :=
    (checked_append 2240 64 77 (checked_append 2240 32 32 (checked_append 2240 16 16 vel2240 vel2256) (checked_append 2272 16 16 vel2272 vel2288)) (checked_append 2304 32 45 (checked_append 2304 16 16 vel2304 vel2320) (checked_append 2336 16 29 vel2336 (checked_append 2352 16 13 vel2352 vel2368))))
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩))
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
