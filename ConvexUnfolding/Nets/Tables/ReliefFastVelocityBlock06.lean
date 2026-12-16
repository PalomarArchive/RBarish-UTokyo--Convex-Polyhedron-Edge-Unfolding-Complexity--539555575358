module
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityTable
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer velocities at the fixed contact faces and turns
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem vel1920 : (List.range' 1920 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1936 : (List.range' 1936 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1952 : (List.range' 1952 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1968 : (List.range' 1968 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel1984 : (List.range' 1984 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2000 : (List.range' 2000 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2016 : (List.range' 2016 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2032 : (List.range' 2032 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2048 : (List.range' 2048 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2064 : (List.range' 2064 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2080 : (List.range' 2080 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2096 : (List.range' 2096 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2112 : (List.range' 2112 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2128 : (List.range' 2128 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2144 : (List.range' 2144 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2160 : (List.range' 2160 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2176 : (List.range' 2176 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2192 : (List.range' 2192 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2208 : (List.range' 2208 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel2224 : (List.range' 2224 16).all velocityMatches=true := by decide +kernel
theorem fast_velocity_1920 (i : Nat) (lo : 1920≤i) (hi : i<2240) : fastVelocityZ i=velocityZ i := by
  have h : (List.range' 1920 320).all velocityMatches=true :=
    (checked_append 1920 160 160 (checked_append 1920 80 80 (checked_append 1920 32 48 (checked_append 1920 16 16 vel1920 vel1936) (checked_append 1952 16 32 vel1952 (checked_append 1968 16 16 vel1968 vel1984))) (checked_append 2000 32 48 (checked_append 2000 16 16 vel2000 vel2016) (checked_append 2032 16 32 vel2032 (checked_append 2048 16 16 vel2048 vel2064)))) (checked_append 2080 80 80 (checked_append 2080 32 48 (checked_append 2080 16 16 vel2080 vel2096) (checked_append 2112 16 32 vel2112 (checked_append 2128 16 16 vel2128 vel2144))) (checked_append 2160 32 48 (checked_append 2160 16 16 vel2160 vel2176) (checked_append 2192 16 32 vel2192 (checked_append 2208 16 16 vel2208 vel2224)))))
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩))
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
