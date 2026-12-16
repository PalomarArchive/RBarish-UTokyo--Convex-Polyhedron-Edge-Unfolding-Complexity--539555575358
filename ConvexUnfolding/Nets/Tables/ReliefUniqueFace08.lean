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
private theorem cases768 : (List.range' 768 4).all repFaceCheck=true := stored_face_range 768 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases772 : (List.range' 772 4).all repFaceCheck=true := stored_face_range 772 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases776 : (List.range' 776 4).all repFaceCheck=true := stored_face_range 776 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases780 : (List.range' 780 4).all repFaceCheck=true := stored_face_range 780 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases784 : (List.range' 784 4).all repFaceCheck=true := stored_face_range 784 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases788 : (List.range' 788 4).all repFaceCheck=true := stored_face_range 788 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases792 : (List.range' 792 4).all repFaceCheck=true := stored_face_range 792 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases796 : (List.range' 796 4).all repFaceCheck=true := stored_face_range 796 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases800 : (List.range' 800 4).all repFaceCheck=true := stored_face_range 800 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases804 : (List.range' 804 4).all repFaceCheck=true := stored_face_range 804 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases808 : (List.range' 808 4).all repFaceCheck=true := stored_face_range 808 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases812 : (List.range' 812 4).all repFaceCheck=true := stored_face_range 812 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases816 : (List.range' 816 4).all repFaceCheck=true := stored_face_range 816 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases820 : (List.range' 820 4).all repFaceCheck=true := stored_face_range 820 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases824 : (List.range' 824 4).all repFaceCheck=true := stored_face_range 824 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases828 : (List.range' 828 4).all repFaceCheck=true := stored_face_range 828 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases832 : (List.range' 832 4).all repFaceCheck=true := stored_face_range 832 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases836 : (List.range' 836 4).all repFaceCheck=true := stored_face_range 836 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases840 : (List.range' 840 4).all repFaceCheck=true := stored_face_range 840 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases844 : (List.range' 844 4).all repFaceCheck=true := stored_face_range 844 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases848 : (List.range' 848 4).all repFaceCheck=true := stored_face_range 848 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases852 : (List.range' 852 4).all repFaceCheck=true := stored_face_range 852 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases856 : (List.range' 856 4).all repFaceCheck=true := stored_face_range 856 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases860 : (List.range' 860 4).all repFaceCheck=true := stored_face_range 860 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
theorem representative_faces_768 (i : Nat) (lo : 768≤i) (hi : i<864) : repFaceCheck i=true := by
  have h : (List.range' 768 96).all repFaceCheck=true :=
    (checked_append 768 48 48 (checked_append 768 24 24 (checked_append 768 12 12 (checked_append 768 4 8 cases768 (checked_append 772 4 4 cases772 cases776)) (checked_append 780 4 8 cases780 (checked_append 784 4 4 cases784 cases788))) (checked_append 792 12 12 (checked_append 792 4 8 cases792 (checked_append 796 4 4 cases796 cases800)) (checked_append 804 4 8 cases804 (checked_append 808 4 4 cases808 cases812)))) (checked_append 816 24 24 (checked_append 816 12 12 (checked_append 816 4 8 cases816 (checked_append 820 4 4 cases820 cases824)) (checked_append 828 4 8 cases828 (checked_append 832 4 4 cases832 cases836))) (checked_append 840 12 12 (checked_append 840 4 8 cases840 (checked_append 844 4 4 cases844 cases848)) (checked_append 852 4 8 cases852 (checked_append 856 4 4 cases856 cases860)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
