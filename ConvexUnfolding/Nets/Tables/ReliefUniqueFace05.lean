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
private theorem cases480 : (List.range' 480 4).all repFaceCheck=true := stored_face_range 480 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases484 : (List.range' 484 4).all repFaceCheck=true := stored_face_range 484 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases488 : (List.range' 488 4).all repFaceCheck=true := stored_face_range 488 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases492 : (List.range' 492 4).all repFaceCheck=true := stored_face_range 492 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases496 : (List.range' 496 4).all repFaceCheck=true := stored_face_range 496 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases500 : (List.range' 500 4).all repFaceCheck=true := stored_face_range 500 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases504 : (List.range' 504 4).all repFaceCheck=true := stored_face_range 504 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases508 : (List.range' 508 4).all repFaceCheck=true := stored_face_range 508 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases512 : (List.range' 512 4).all repFaceCheck=true := stored_face_range 512 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases516 : (List.range' 516 4).all repFaceCheck=true := stored_face_range 516 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases520 : (List.range' 520 4).all repFaceCheck=true := stored_face_range 520 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases524 : (List.range' 524 4).all repFaceCheck=true := stored_face_range 524 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases528 : (List.range' 528 4).all repFaceCheck=true := stored_face_range 528 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases532 : (List.range' 532 4).all repFaceCheck=true := stored_face_range 532 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases536 : (List.range' 536 4).all repFaceCheck=true := stored_face_range 536 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases540 : (List.range' 540 4).all repFaceCheck=true := stored_face_range 540 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases544 : (List.range' 544 4).all repFaceCheck=true := stored_face_range 544 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases548 : (List.range' 548 4).all repFaceCheck=true := stored_face_range 548 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases552 : (List.range' 552 4).all repFaceCheck=true := stored_face_range 552 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases556 : (List.range' 556 4).all repFaceCheck=true := stored_face_range 556 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases560 : (List.range' 560 4).all repFaceCheck=true := stored_face_range 560 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases564 : (List.range' 564 4).all repFaceCheck=true := stored_face_range 564 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases568 : (List.range' 568 4).all repFaceCheck=true := stored_face_range 568 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases572 : (List.range' 572 4).all repFaceCheck=true := stored_face_range 572 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
theorem representative_faces_480 (i : Nat) (lo : 480≤i) (hi : i<576) : repFaceCheck i=true := by
  have h : (List.range' 480 96).all repFaceCheck=true :=
    (checked_append 480 48 48 (checked_append 480 24 24 (checked_append 480 12 12 (checked_append 480 4 8 cases480 (checked_append 484 4 4 cases484 cases488)) (checked_append 492 4 8 cases492 (checked_append 496 4 4 cases496 cases500))) (checked_append 504 12 12 (checked_append 504 4 8 cases504 (checked_append 508 4 4 cases508 cases512)) (checked_append 516 4 8 cases516 (checked_append 520 4 4 cases520 cases524)))) (checked_append 528 24 24 (checked_append 528 12 12 (checked_append 528 4 8 cases528 (checked_append 532 4 4 cases532 cases536)) (checked_append 540 4 8 cases540 (checked_append 544 4 4 cases544 cases548))) (checked_append 552 12 12 (checked_append 552 4 8 cases552 (checked_append 556 4 4 cases556 cases560)) (checked_append 564 4 8 cases564 (checked_append 568 4 4 cases568 cases572)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
