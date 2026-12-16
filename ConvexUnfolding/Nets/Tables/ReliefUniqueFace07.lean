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
private theorem cases672 : (List.range' 672 4).all repFaceCheck=true := stored_face_range 672 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases676 : (List.range' 676 4).all repFaceCheck=true := stored_face_range 676 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases680 : (List.range' 680 4).all repFaceCheck=true := stored_face_range 680 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases684 : (List.range' 684 4).all repFaceCheck=true := stored_face_range 684 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases688 : (List.range' 688 4).all repFaceCheck=true := stored_face_range 688 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases692 : (List.range' 692 4).all repFaceCheck=true := stored_face_range 692 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases696 : (List.range' 696 4).all repFaceCheck=true := stored_face_range 696 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases700 : (List.range' 700 4).all repFaceCheck=true := stored_face_range 700 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases704 : (List.range' 704 4).all repFaceCheck=true := stored_face_range 704 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases708 : (List.range' 708 4).all repFaceCheck=true := stored_face_range 708 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases712 : (List.range' 712 4).all repFaceCheck=true := stored_face_range 712 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases716 : (List.range' 716 4).all repFaceCheck=true := stored_face_range 716 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases720 : (List.range' 720 4).all repFaceCheck=true := stored_face_range 720 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases724 : (List.range' 724 4).all repFaceCheck=true := stored_face_range 724 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases728 : (List.range' 728 4).all repFaceCheck=true := stored_face_range 728 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases732 : (List.range' 732 4).all repFaceCheck=true := stored_face_range 732 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases736 : (List.range' 736 4).all repFaceCheck=true := stored_face_range 736 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases740 : (List.range' 740 4).all repFaceCheck=true := stored_face_range 740 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases744 : (List.range' 744 4).all repFaceCheck=true := stored_face_range 744 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases748 : (List.range' 748 4).all repFaceCheck=true := stored_face_range 748 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases752 : (List.range' 752 4).all repFaceCheck=true := stored_face_range 752 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases756 : (List.range' 756 4).all repFaceCheck=true := stored_face_range 756 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases760 : (List.range' 760 4).all repFaceCheck=true := stored_face_range 760 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases764 : (List.range' 764 4).all repFaceCheck=true := stored_face_range 764 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
theorem representative_faces_672 (i : Nat) (lo : 672≤i) (hi : i<768) : repFaceCheck i=true := by
  have h : (List.range' 672 96).all repFaceCheck=true :=
    (checked_append 672 48 48 (checked_append 672 24 24 (checked_append 672 12 12 (checked_append 672 4 8 cases672 (checked_append 676 4 4 cases676 cases680)) (checked_append 684 4 8 cases684 (checked_append 688 4 4 cases688 cases692))) (checked_append 696 12 12 (checked_append 696 4 8 cases696 (checked_append 700 4 4 cases700 cases704)) (checked_append 708 4 8 cases708 (checked_append 712 4 4 cases712 cases716)))) (checked_append 720 24 24 (checked_append 720 12 12 (checked_append 720 4 8 cases720 (checked_append 724 4 4 cases724 cases728)) (checked_append 732 4 8 cases732 (checked_append 736 4 4 cases736 cases740))) (checked_append 744 12 12 (checked_append 744 4 8 cases744 (checked_append 748 4 4 cases748 cases752)) (checked_append 756 4 8 cases756 (checked_append 760 4 4 cases760 cases764)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
