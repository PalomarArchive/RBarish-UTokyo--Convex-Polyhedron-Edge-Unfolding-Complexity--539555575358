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
private theorem cases384 : (List.range' 384 4).all repFaceCheck=true := stored_face_range 384 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases388 : (List.range' 388 4).all repFaceCheck=true := stored_face_range 388 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases392 : (List.range' 392 4).all repFaceCheck=true := stored_face_range 392 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases396 : (List.range' 396 4).all repFaceCheck=true := stored_face_range 396 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases400 : (List.range' 400 4).all repFaceCheck=true := stored_face_range 400 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases404 : (List.range' 404 4).all repFaceCheck=true := stored_face_range 404 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases408 : (List.range' 408 4).all repFaceCheck=true := stored_face_range 408 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases412 : (List.range' 412 4).all repFaceCheck=true := stored_face_range 412 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases416 : (List.range' 416 4).all repFaceCheck=true := stored_face_range 416 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases420 : (List.range' 420 4).all repFaceCheck=true := stored_face_range 420 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases424 : (List.range' 424 4).all repFaceCheck=true := stored_face_range 424 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases428 : (List.range' 428 4).all repFaceCheck=true := stored_face_range 428 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases432 : (List.range' 432 4).all repFaceCheck=true := stored_face_range 432 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases436 : (List.range' 436 4).all repFaceCheck=true := stored_face_range 436 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases440 : (List.range' 440 4).all repFaceCheck=true := stored_face_range 440 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases444 : (List.range' 444 4).all repFaceCheck=true := stored_face_range 444 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases448 : (List.range' 448 4).all repFaceCheck=true := stored_face_range 448 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases452 : (List.range' 452 4).all repFaceCheck=true := stored_face_range 452 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases456 : (List.range' 456 4).all repFaceCheck=true := stored_face_range 456 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases460 : (List.range' 460 4).all repFaceCheck=true := stored_face_range 460 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases464 : (List.range' 464 4).all repFaceCheck=true := stored_face_range 464 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases468 : (List.range' 468 4).all repFaceCheck=true := stored_face_range 468 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases472 : (List.range' 472 4).all repFaceCheck=true := stored_face_range 472 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases476 : (List.range' 476 4).all repFaceCheck=true := stored_face_range 476 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
theorem representative_faces_384 (i : Nat) (lo : 384≤i) (hi : i<480) : repFaceCheck i=true := by
  have h : (List.range' 384 96).all repFaceCheck=true :=
    (checked_append 384 48 48 (checked_append 384 24 24 (checked_append 384 12 12 (checked_append 384 4 8 cases384 (checked_append 388 4 4 cases388 cases392)) (checked_append 396 4 8 cases396 (checked_append 400 4 4 cases400 cases404))) (checked_append 408 12 12 (checked_append 408 4 8 cases408 (checked_append 412 4 4 cases412 cases416)) (checked_append 420 4 8 cases420 (checked_append 424 4 4 cases424 cases428)))) (checked_append 432 24 24 (checked_append 432 12 12 (checked_append 432 4 8 cases432 (checked_append 436 4 4 cases436 cases440)) (checked_append 444 4 8 cases444 (checked_append 448 4 4 cases448 cases452))) (checked_append 456 12 12 (checked_append 456 4 8 cases456 (checked_append 460 4 4 cases460 cases464)) (checked_append 468 4 8 cases468 (checked_append 472 4 4 cases472 cases476)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
