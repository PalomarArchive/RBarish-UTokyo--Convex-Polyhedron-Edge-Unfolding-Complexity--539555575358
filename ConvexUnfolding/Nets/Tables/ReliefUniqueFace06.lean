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
private theorem cases576 : (List.range' 576 4).all repFaceCheck=true := stored_face_range 576 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases580 : (List.range' 580 4).all repFaceCheck=true := stored_face_range 580 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases584 : (List.range' 584 4).all repFaceCheck=true := stored_face_range 584 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases588 : (List.range' 588 4).all repFaceCheck=true := stored_face_range 588 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases592 : (List.range' 592 4).all repFaceCheck=true := stored_face_range 592 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases596 : (List.range' 596 4).all repFaceCheck=true := stored_face_range 596 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases600 : (List.range' 600 4).all repFaceCheck=true := stored_face_range 600 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases604 : (List.range' 604 4).all repFaceCheck=true := stored_face_range 604 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases608 : (List.range' 608 4).all repFaceCheck=true := stored_face_range 608 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases612 : (List.range' 612 4).all repFaceCheck=true := stored_face_range 612 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases616 : (List.range' 616 4).all repFaceCheck=true := stored_face_range 616 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases620 : (List.range' 620 4).all repFaceCheck=true := stored_face_range 620 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases624 : (List.range' 624 4).all repFaceCheck=true := stored_face_range 624 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases628 : (List.range' 628 4).all repFaceCheck=true := stored_face_range 628 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases632 : (List.range' 632 4).all repFaceCheck=true := stored_face_range 632 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases636 : (List.range' 636 4).all repFaceCheck=true := stored_face_range 636 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases640 : (List.range' 640 4).all repFaceCheck=true := stored_face_range 640 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases644 : (List.range' 644 4).all repFaceCheck=true := stored_face_range 644 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases648 : (List.range' 648 4).all repFaceCheck=true := stored_face_range 648 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases652 : (List.range' 652 4).all repFaceCheck=true := stored_face_range 652 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases656 : (List.range' 656 4).all repFaceCheck=true := stored_face_range 656 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases660 : (List.range' 660 4).all repFaceCheck=true := stored_face_range 660 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases664 : (List.range' 664 4).all repFaceCheck=true := stored_face_range 664 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases668 : (List.range' 668 4).all repFaceCheck=true := stored_face_range 668 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
theorem representative_faces_576 (i : Nat) (lo : 576≤i) (hi : i<672) : repFaceCheck i=true := by
  have h : (List.range' 576 96).all repFaceCheck=true :=
    (checked_append 576 48 48 (checked_append 576 24 24 (checked_append 576 12 12 (checked_append 576 4 8 cases576 (checked_append 580 4 4 cases580 cases584)) (checked_append 588 4 8 cases588 (checked_append 592 4 4 cases592 cases596))) (checked_append 600 12 12 (checked_append 600 4 8 cases600 (checked_append 604 4 4 cases604 cases608)) (checked_append 612 4 8 cases612 (checked_append 616 4 4 cases616 cases620)))) (checked_append 624 24 24 (checked_append 624 12 12 (checked_append 624 4 8 cases624 (checked_append 628 4 4 cases628 cases632)) (checked_append 636 4 8 cases636 (checked_append 640 4 4 cases640 cases644))) (checked_append 648 12 12 (checked_append 648 4 8 cases648 (checked_append 652 4 4 cases652 cases656)) (checked_append 660 4 8 cases660 (checked_append 664 4 4 cases664 cases668)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
