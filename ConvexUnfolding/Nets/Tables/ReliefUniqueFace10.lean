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
private theorem cases960 : (List.range' 960 4).all repFaceCheck=true := stored_face_range 960 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases964 : (List.range' 964 4).all repFaceCheck=true := stored_face_range 964 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases968 : (List.range' 968 4).all repFaceCheck=true := stored_face_range 968 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases972 : (List.range' 972 4).all repFaceCheck=true := stored_face_range 972 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases976 : (List.range' 976 4).all repFaceCheck=true := stored_face_range 976 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases980 : (List.range' 980 4).all repFaceCheck=true := stored_face_range 980 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases984 : (List.range' 984 4).all repFaceCheck=true := stored_face_range 984 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases988 : (List.range' 988 4).all repFaceCheck=true := stored_face_range 988 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases992 : (List.range' 992 4).all repFaceCheck=true := stored_face_range 992 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases996 : (List.range' 996 4).all repFaceCheck=true := stored_face_range 996 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1000 : (List.range' 1000 4).all repFaceCheck=true := stored_face_range 1000 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1004 : (List.range' 1004 4).all repFaceCheck=true := stored_face_range 1004 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1008 : (List.range' 1008 4).all repFaceCheck=true := stored_face_range 1008 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1012 : (List.range' 1012 4).all repFaceCheck=true := stored_face_range 1012 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1016 : (List.range' 1016 4).all repFaceCheck=true := stored_face_range 1016 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1020 : (List.range' 1020 4).all repFaceCheck=true := stored_face_range 1020 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1024 : (List.range' 1024 4).all repFaceCheck=true := stored_face_range 1024 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1028 : (List.range' 1028 4).all repFaceCheck=true := stored_face_range 1028 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1032 : (List.range' 1032 4).all repFaceCheck=true := stored_face_range 1032 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1036 : (List.range' 1036 4).all repFaceCheck=true := stored_face_range 1036 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1040 : (List.range' 1040 4).all repFaceCheck=true := stored_face_range 1040 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1044 : (List.range' 1044 4).all repFaceCheck=true := stored_face_range 1044 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1048 : (List.range' 1048 4).all repFaceCheck=true := stored_face_range 1048 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1052 : (List.range' 1052 4).all repFaceCheck=true := stored_face_range 1052 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
theorem representative_faces_960 (i : Nat) (lo : 960≤i) (hi : i<1056) : repFaceCheck i=true := by
  have h : (List.range' 960 96).all repFaceCheck=true :=
    (checked_append 960 48 48 (checked_append 960 24 24 (checked_append 960 12 12 (checked_append 960 4 8 cases960 (checked_append 964 4 4 cases964 cases968)) (checked_append 972 4 8 cases972 (checked_append 976 4 4 cases976 cases980))) (checked_append 984 12 12 (checked_append 984 4 8 cases984 (checked_append 988 4 4 cases988 cases992)) (checked_append 996 4 8 cases996 (checked_append 1000 4 4 cases1000 cases1004)))) (checked_append 1008 24 24 (checked_append 1008 12 12 (checked_append 1008 4 8 cases1008 (checked_append 1012 4 4 cases1012 cases1016)) (checked_append 1020 4 8 cases1020 (checked_append 1024 4 4 cases1024 cases1028))) (checked_append 1032 12 12 (checked_append 1032 4 8 cases1032 (checked_append 1036 4 4 cases1036 cases1040)) (checked_append 1044 4 8 cases1044 (checked_append 1048 4 4 cases1048 cases1052)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
