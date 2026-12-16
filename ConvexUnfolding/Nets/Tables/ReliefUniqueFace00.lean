module
public import ConvexUnfolding.Nets.Tables.ReliefLookupFace
public import ConvexUnfolding.Nets.Tables.ReliefFaceClasses
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Projected velocities at representative chart faces
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem cases0 : (List.range' 0 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases4 : (List.range' 4 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases8 : (List.range' 8 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases12 : (List.range' 12 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases16 : (List.range' 16 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases20 : (List.range' 20 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases24 : (List.range' 24 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases28 : (List.range' 28 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases32 : (List.range' 32 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases36 : (List.range' 36 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases40 : (List.range' 40 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases44 : (List.range' 44 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases48 : (List.range' 48 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases52 : (List.range' 52 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases56 : (List.range' 56 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases60 : (List.range' 60 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases64 : (List.range' 64 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases68 : (List.range' 68 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases72 : (List.range' 72 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases76 : (List.range' 76 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases80 : (List.range' 80 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases84 : (List.range' 84 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases88 : (List.range' 88 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem cases92 : (List.range' 92 4).all repFaceCheck=true := by rw [← RecordCache.Fast.repFaceCheckF2_eq]; decide +kernel
theorem representative_faces_0 (i : Nat) (lo : 0≤i) (hi : i<96) : repFaceCheck i=true := by
  have h : (List.range' 0 96).all repFaceCheck=true :=
    (checked_append 0 48 48 (checked_append 0 24 24 (checked_append 0 12 12 (checked_append 0 4 8 cases0 (checked_append 4 4 4 cases4 cases8)) (checked_append 12 4 8 cases12 (checked_append 16 4 4 cases16 cases20))) (checked_append 24 12 12 (checked_append 24 4 8 cases24 (checked_append 28 4 4 cases28 cases32)) (checked_append 36 4 8 cases36 (checked_append 40 4 4 cases40 cases44)))) (checked_append 48 24 24 (checked_append 48 12 12 (checked_append 48 4 8 cases48 (checked_append 52 4 4 cases52 cases56)) (checked_append 60 4 8 cases60 (checked_append 64 4 4 cases64 cases68))) (checked_append 72 12 12 (checked_append 72 4 8 cases72 (checked_append 76 4 4 cases76 cases80)) (checked_append 84 4 8 cases84 (checked_append 88 4 4 cases88 cases92)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
