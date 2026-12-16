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
private theorem cases1056 : (List.range' 1056 4).all repFaceCheck=true := stored_face_range 1056 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1060 : (List.range' 1060 4).all repFaceCheck=true := stored_face_range 1060 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1064 : (List.range' 1064 4).all repFaceCheck=true := stored_face_range 1064 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1068 : (List.range' 1068 4).all repFaceCheck=true := stored_face_range 1068 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1072 : (List.range' 1072 4).all repFaceCheck=true := stored_face_range 1072 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1076 : (List.range' 1076 4).all repFaceCheck=true := stored_face_range 1076 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1080 : (List.range' 1080 4).all repFaceCheck=true := stored_face_range 1080 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases1084 : (List.range' 1084 2).all repFaceCheck=true := stored_face_range 1084 2 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
theorem representative_faces_1056 (i : Nat) (lo : 1056≤i) (hi : i<1086) : repFaceCheck i=true := by
  have h : (List.range' 1056 30).all repFaceCheck=true :=
    (checked_append 1056 16 14 (checked_append 1056 8 8 (checked_append 1056 4 4 cases1056 cases1060) (checked_append 1064 4 4 cases1064 cases1068)) (checked_append 1072 8 6 (checked_append 1072 4 4 cases1072 cases1076) (checked_append 1080 4 2 cases1080 cases1084)))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
