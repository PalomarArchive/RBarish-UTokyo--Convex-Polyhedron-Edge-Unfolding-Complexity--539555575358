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
private theorem cases192 : (List.range' 192 4).all repFaceCheck=true := stored_face_range 192 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases196 : (List.range' 196 4).all repFaceCheck=true := stored_face_range 196 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases200 : (List.range' 200 4).all repFaceCheck=true := stored_face_range 200 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases204 : (List.range' 204 4).all repFaceCheck=true := stored_face_range 204 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases208 : (List.range' 208 4).all repFaceCheck=true := stored_face_range 208 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases212 : (List.range' 212 4).all repFaceCheck=true := stored_face_range 212 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases216 : (List.range' 216 4).all repFaceCheck=true := stored_face_range 216 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases220 : (List.range' 220 4).all repFaceCheck=true := stored_face_range 220 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases224 : (List.range' 224 4).all repFaceCheck=true := stored_face_range 224 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases228 : (List.range' 228 4).all repFaceCheck=true := stored_face_range 228 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases232 : (List.range' 232 4).all repFaceCheck=true := stored_face_range 232 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases236 : (List.range' 236 4).all repFaceCheck=true := stored_face_range 236 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases240 : (List.range' 240 4).all repFaceCheck=true := stored_face_range 240 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases244 : (List.range' 244 4).all repFaceCheck=true := stored_face_range 244 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases248 : (List.range' 248 4).all repFaceCheck=true := stored_face_range 248 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases252 : (List.range' 252 4).all repFaceCheck=true := stored_face_range 252 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases256 : (List.range' 256 4).all repFaceCheck=true := stored_face_range 256 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases260 : (List.range' 260 4).all repFaceCheck=true := stored_face_range 260 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases264 : (List.range' 264 4).all repFaceCheck=true := stored_face_range 264 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases268 : (List.range' 268 4).all repFaceCheck=true := stored_face_range 268 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases272 : (List.range' 272 4).all repFaceCheck=true := stored_face_range 272 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases276 : (List.range' 276 4).all repFaceCheck=true := stored_face_range 276 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases280 : (List.range' 280 4).all repFaceCheck=true := stored_face_range 280 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
set_option maxRecDepth 16000 in
private theorem cases284 : (List.range' 284 4).all repFaceCheck=true := stored_face_range 284 4 (by rw [← RecordCache.Fast.storedRepFaceF_eq]; decide +kernel)
theorem representative_faces_192 (i : Nat) (lo : 192≤i) (hi : i<288) : repFaceCheck i=true := by
  have h : (List.range' 192 96).all repFaceCheck=true :=
    (checked_append 192 48 48 (checked_append 192 24 24 (checked_append 192 12 12 (checked_append 192 4 8 cases192 (checked_append 196 4 4 cases196 cases200)) (checked_append 204 4 8 cases204 (checked_append 208 4 4 cases208 cases212))) (checked_append 216 12 12 (checked_append 216 4 8 cases216 (checked_append 220 4 4 cases220 cases224)) (checked_append 228 4 8 cases228 (checked_append 232 4 4 cases232 cases236)))) (checked_append 240 24 24 (checked_append 240 12 12 (checked_append 240 4 8 cases240 (checked_append 244 4 4 cases244 cases248)) (checked_append 252 4 8 cases252 (checked_append 256 4 4 cases256 cases260))) (checked_append 264 12 12 (checked_append 264 4 8 cases264 (checked_append 268 4 4 cases268 cases272)) (checked_append 276 4 8 cases276 (checked_append 280 4 4 cases280 cases284)))))
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
