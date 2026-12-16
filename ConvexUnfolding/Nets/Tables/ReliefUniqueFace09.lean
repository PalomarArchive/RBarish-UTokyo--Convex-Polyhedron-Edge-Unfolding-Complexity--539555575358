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
private theorem cases864 : (List.range' 864 4).all repFaceCheck=true := stored_face_range 864 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases868 : (List.range' 868 4).all repFaceCheck=true := stored_face_range 868 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases872 : (List.range' 872 4).all repFaceCheck=true := stored_face_range 872 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases876 : (List.range' 876 4).all repFaceCheck=true := stored_face_range 876 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases880 : (List.range' 880 4).all repFaceCheck=true := stored_face_range 880 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases884 : (List.range' 884 4).all repFaceCheck=true := stored_face_range 884 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases888 : (List.range' 888 4).all repFaceCheck=true := stored_face_range 888 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases892 : (List.range' 892 4).all repFaceCheck=true := stored_face_range 892 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases896 : (List.range' 896 4).all repFaceCheck=true := stored_face_range 896 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases900 : (List.range' 900 4).all repFaceCheck=true := stored_face_range 900 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases904 : (List.range' 904 4).all repFaceCheck=true := stored_face_range 904 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases908 : (List.range' 908 4).all repFaceCheck=true := stored_face_range 908 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases912 : (List.range' 912 4).all repFaceCheck=true := stored_face_range 912 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases916 : (List.range' 916 4).all repFaceCheck=true := stored_face_range 916 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases920 : (List.range' 920 4).all repFaceCheck=true := stored_face_range 920 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases924 : (List.range' 924 4).all repFaceCheck=true := stored_face_range 924 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases928 : (List.range' 928 4).all repFaceCheck=true := stored_face_range 928 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases932 : (List.range' 932 4).all repFaceCheck=true := stored_face_range 932 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases936 : (List.range' 936 4).all repFaceCheck=true := stored_face_range 936 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases940 : (List.range' 940 4).all repFaceCheck=true := stored_face_range 940 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases944 : (List.range' 944 4).all repFaceCheck=true := stored_face_range 944 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases948 : (List.range' 948 4).all repFaceCheck=true := stored_face_range 948 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases952 : (List.range' 952 4).all repFaceCheck=true := stored_face_range 952 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases956 : (List.range' 956 4).all repFaceCheck=true := stored_face_range 956 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
theorem representative_faces_864 (i : Nat) (lo : 864≤i) (hi : i<960) : repFaceCheck i=true := by
  have h : (List.range' 864 96).all repFaceCheck=true :=
    (checked_append 864 48 48 (checked_append 864 24 24 (checked_append 864 12 12 (checked_append 864 4 8 cases864 (checked_append 868 4 4 cases868 cases872)) (checked_append 876 4 8 cases876 (checked_append 880 4 4 cases880 cases884))) (checked_append 888 12 12 (checked_append 888 4 8 cases888 (checked_append 892 4 4 cases892 cases896)) (checked_append 900 4 8 cases900 (checked_append 904 4 4 cases904 cases908)))) (checked_append 912 24 24 (checked_append 912 12 12 (checked_append 912 4 8 cases912 (checked_append 916 4 4 cases916 cases920)) (checked_append 924 4 8 cases924 (checked_append 928 4 4 cases928 cases932))) (checked_append 936 12 12 (checked_append 936 4 8 cases936 (checked_append 940 4 4 cases940 cases944)) (checked_append 948 4 8 cases948 (checked_append 952 4 4 cases952 cases956)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
