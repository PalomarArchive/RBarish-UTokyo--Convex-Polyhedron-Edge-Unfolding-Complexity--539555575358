module
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityTable
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer velocities at the fixed contact faces and turns
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem vel0 : (List.range' 0 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel16 : (List.range' 16 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel32 : (List.range' 32 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel48 : (List.range' 48 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel64 : (List.range' 64 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel80 : (List.range' 80 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel96 : (List.range' 96 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel112 : (List.range' 112 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel128 : (List.range' 128 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel144 : (List.range' 144 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel160 : (List.range' 160 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel176 : (List.range' 176 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel192 : (List.range' 192 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel208 : (List.range' 208 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel224 : (List.range' 224 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel240 : (List.range' 240 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel256 : (List.range' 256 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel272 : (List.range' 272 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel288 : (List.range' 288 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel304 : (List.range' 304 16).all velocityMatches=true := by decide +kernel
theorem fast_velocity_0 (i : Nat) (lo : 0≤i) (hi : i<320) : fastVelocityZ i=velocityZ i := by
  have h : (List.range' 0 320).all velocityMatches=true :=
    (checked_append 0 160 160 (checked_append 0 80 80 (checked_append 0 32 48 (checked_append 0 16 16 vel0 vel16) (checked_append 32 16 32 vel32 (checked_append 48 16 16 vel48 vel64))) (checked_append 80 32 48 (checked_append 80 16 16 vel80 vel96) (checked_append 112 16 32 vel112 (checked_append 128 16 16 vel128 vel144)))) (checked_append 160 80 80 (checked_append 160 32 48 (checked_append 160 16 16 vel160 vel176) (checked_append 192 16 32 vel192 (checked_append 208 16 16 vel208 vel224))) (checked_append 240 32 48 (checked_append 240 16 16 vel240 vel256) (checked_append 272 16 32 vel272 (checked_append 288 16 16 vel288 vel304)))))
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩))
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
