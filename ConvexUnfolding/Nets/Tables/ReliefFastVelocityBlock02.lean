module
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocityTable
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer velocities at the fixed contact faces and turns
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem vel640 : (List.range' 640 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel656 : (List.range' 656 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel672 : (List.range' 672 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel688 : (List.range' 688 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel704 : (List.range' 704 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel720 : (List.range' 720 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel736 : (List.range' 736 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel752 : (List.range' 752 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel768 : (List.range' 768 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel784 : (List.range' 784 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel800 : (List.range' 800 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel816 : (List.range' 816 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel832 : (List.range' 832 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel848 : (List.range' 848 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel864 : (List.range' 864 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel880 : (List.range' 880 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel896 : (List.range' 896 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel912 : (List.range' 912 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel928 : (List.range' 928 16).all velocityMatches=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem vel944 : (List.range' 944 16).all velocityMatches=true := by decide +kernel
theorem fast_velocity_640 (i : Nat) (lo : 640≤i) (hi : i<960) : fastVelocityZ i=velocityZ i := by
  have h : (List.range' 640 320).all velocityMatches=true :=
    (checked_append 640 160 160 (checked_append 640 80 80 (checked_append 640 32 48 (checked_append 640 16 16 vel640 vel656) (checked_append 672 16 32 vel672 (checked_append 688 16 16 vel688 vel704))) (checked_append 720 32 48 (checked_append 720 16 16 vel720 vel736) (checked_append 752 16 32 vel752 (checked_append 768 16 16 vel768 vel784)))) (checked_append 800 80 80 (checked_append 800 32 48 (checked_append 800 16 16 vel800 vel816) (checked_append 832 16 32 vel832 (checked_append 848 16 16 vel848 vel864))) (checked_append 880 32 48 (checked_append 880 16 16 vel880 vel896) (checked_append 912 16 32 vel912 (checked_append 928 16 16 vel928 vel944)))))
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩))
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
