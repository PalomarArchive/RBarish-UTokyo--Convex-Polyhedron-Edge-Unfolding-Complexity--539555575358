module
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityBlock00
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityBlock01
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityBlock02
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityBlock03
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityBlock04
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityBlock05
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityBlock06
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityBlock07
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer velocities at the fixed contact faces and turns
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
theorem fastVelocityZ_eq (i : Nat) : fastVelocityZ i=velocityZ i := by
  by_cases h320 : i<320
  · exact fast_velocity_0 i (by omega) h320
  by_cases h640 : i<640
  · exact fast_velocity_320 i (by omega) h640
  by_cases h960 : i<960
  · exact fast_velocity_640 i (by omega) h960
  by_cases h1280 : i<1280
  · exact fast_velocity_960 i (by omega) h1280
  by_cases h1600 : i<1600
  · exact fast_velocity_1280 i (by omega) h1600
  by_cases h1920 : i<1920
  · exact fast_velocity_1600 i (by omega) h1920
  by_cases h2240 : i<2240
  · exact fast_velocity_1920 i (by omega) h2240
  by_cases h2381 : i<2381
  · exact fast_velocity_2240 i (by omega) h2381
  simp only [fastVelocityZ,if_neg (show ¬i≤2380 by omega)]
#print axioms fastVelocityZ_eq
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
