module
public import ConvexUnfolding.Nets.Tables.ReliefLookupStored
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalStored
public import ConvexUnfolding.Nets.Tables.ReliefFaceClasses
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Projected velocities at representative chart faces
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
set_option maxRecDepth 16000 in
private theorem cases288 : (List.range' 288 4).all repFaceCheck=true := stored_face_range 288 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases292 : (List.range' 292 4).all repFaceCheck=true := stored_face_range 292 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases296 : (List.range' 296 4).all repFaceCheck=true := stored_face_range 296 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases300 : (List.range' 300 4).all repFaceCheck=true := stored_face_range 300 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases304 : (List.range' 304 4).all repFaceCheck=true := stored_face_range 304 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases308 : (List.range' 308 4).all repFaceCheck=true := stored_face_range 308 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases312 : (List.range' 312 4).all repFaceCheck=true := stored_face_range 312 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases316 : (List.range' 316 4).all repFaceCheck=true := stored_face_range 316 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases320 : (List.range' 320 4).all repFaceCheck=true := stored_face_range 320 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases324 : (List.range' 324 4).all repFaceCheck=true := stored_face_range 324 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases328 : (List.range' 328 4).all repFaceCheck=true := stored_face_range 328 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases332 : (List.range' 332 4).all repFaceCheck=true := stored_face_range 332 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases336 : (List.range' 336 4).all repFaceCheck=true := stored_face_range 336 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases340 : (List.range' 340 4).all repFaceCheck=true := stored_face_range 340 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases344 : (List.range' 344 4).all repFaceCheck=true := stored_face_range 344 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases348 : (List.range' 348 4).all repFaceCheck=true := stored_face_range 348 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases352 : (List.range' 352 4).all repFaceCheck=true := stored_face_range 352 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases356 : (List.range' 356 4).all repFaceCheck=true := stored_face_range 356 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases360 : (List.range' 360 4).all repFaceCheck=true := stored_face_range 360 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases364 : (List.range' 364 4).all repFaceCheck=true := stored_face_range 364 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases368 : (List.range' 368 4).all repFaceCheck=true := stored_face_range 368 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases372 : (List.range' 372 4).all repFaceCheck=true := stored_face_range 372 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases376 : (List.range' 376 4).all repFaceCheck=true := stored_face_range 376 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases380 : (List.range' 380 4).all repFaceCheck=true := stored_face_range 380 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
theorem representative_faces_288 (i : Nat) (lo : 288≤i) (hi : i<384) : repFaceCheck i=true := by
  have h : (List.range' 288 96).all repFaceCheck=true :=
    (checked_append 288 48 48 (checked_append 288 24 24 (checked_append 288 12 12 (checked_append 288 4 8 cases288 (checked_append 292 4 4 cases292 cases296)) (checked_append 300 4 8 cases300 (checked_append 304 4 4 cases304 cases308))) (checked_append 312 12 12 (checked_append 312 4 8 cases312 (checked_append 316 4 4 cases316 cases320)) (checked_append 324 4 8 cases324 (checked_append 328 4 4 cases328 cases332)))) (checked_append 336 24 24 (checked_append 336 12 12 (checked_append 336 4 8 cases336 (checked_append 340 4 4 cases340 cases344)) (checked_append 348 4 8 cases348 (checked_append 352 4 4 cases352 cases356))) (checked_append 360 12 12 (checked_append 360 4 8 cases360 (checked_append 364 4 4 cases364 cases368)) (checked_append 372 4 8 cases372 (checked_append 376 4 4 cases376 cases380)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
